import Lean.Data.Json
import DeTax.MinijobStatus
import DeGlobal.Y2026.Pit.Assess
import DeGlobal.Y2026.Pit.Pap

-- Copied from the vendored 1.x `DeTax/Legacy.lean` (namespace DeTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace DeTax26R
/-!
# `detax`: canonical households in, contract outputs out (JSONL)

    detax [FILE] [--kist=800|900] [--separate]
    --oecd: the OECD Taxing Wages convention (round 1, improve-continental): the § 31 Günstigerprüfung compares the
      Freibeträge of all children with all the Kindergeld at once (as --all-children-together; the OECD and GETTSIM
      read it so); the default (statute mode) tests child by child, oldest first (FINDINGS, M100_67).

Reads one household per line (CONTRACT.md format) from FILE or stdin and writes one result per line, same order.
Money is printed in euros with cents where the law counts cents (Soli, Kirchensteuer, Abgeltungsteuer, social
contributions); the tariff tax is whole euros. `incomeTax` = Einkommensteuer by the tariff after the Günstigerprüfung
of § 31 (without the Kindergeld that § 2 (6) adds back when the Freibeträge win; that Kindergeld is instead left out
of `benefits`) plus the Abgeltungsteuer of § 32d (1) on capital income (or nothing, when § 32d (6) puts capital
income into the tariff). `--separate` assesses married couples individually (§ 26a) instead of jointly.
-/

open Lean DeTax26

def numInt (j : Json) : Int :=
  match j.getNum? with
  | .ok n => if n.exponent = 0 then n.mantissa else n.mantissa / (10 ^ n.exponent : Nat)
  | .error _ => 0

def field (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok v => numInt v
  | .error _ => 0

def parseAdult (j : Json) : Adult :=
  { age := field j "age", wages := field j "wages", selfEmployment := field j "selfEmployment",
    pension := field j "pension" + max 0 (field j "deBasisrentePayout"),
    basisrentePayout := max 0 (field j "deBasisrentePayout"),
    occupationalCapital := max 0 (min (field j "retirementLumpSum") (field j "deOrdinaryOccupationalCapital")),
    pensionStartYear := ((j.getObjValD "pensionStartYear").getInt?.toOption).getD 0,
    pensionAnnualTaxFreeCents := (j.getObjValD "pensionAnnualTaxFreeCents").getInt?.toOption,
    versorgungsbezug := max 0 (field j "deVersorgungsbezug"),
    versorgungsbeginn := ((j.getObjValD "deVersorgungsbeginn").getInt?.toOption).getD 0,
    ordinaryTermination := field j "deOrdinaryTerminationIncome", -- EStG §§19,24,32a; internal assessment component
    pensionPayrollOnly := max 0 (min (field j "employerPensionContribution") (field j "dePensionPayrollOnly")),
    minijobPensionInsured := j.getObjValD "minijobPensionInsured" == Json.bool true,
    minijobIndividuallyTaxed := j.getObjValD "minijobIndividuallyTaxed" == Json.bool true,
    minijobFlatTax := j.getObjValD "minijobFlatTax" == Json.bool true,
    agriculturalPensionInsured := j.getObjValD "agriculturalPensionInsured" == Json.bool true,
    agriculturalPensionFullYear := j.getObjValD "agriculturalPensionFullYear" == Json.bool true,
    agriculturalPensionNoSubsidy := j.getObjValD "agriculturalPensionNoSubsidy" == Json.bool true,
    voluntaryGkvNoSickPay := j.getObjValD "voluntaryGkvNoSickPay" == Json.bool true,
    voluntaryGkvAssessedIncomeComplete := j.getObjValD "voluntaryGkvAssessedIncomeComplete" == Json.bool true,
    voluntaryGkvPriorCapitalEqualsCurrent := j.getObjValD "voluntaryGkvPriorCapitalEqualsCurrent" == Json.bool true,
    voluntaryGkvVerifiedCapitalNet := GermanCapitalProof.amount j,
    voluntaryGkvCapitalProofFullYear := j.getObjValD "voluntaryGkvCapitalProofFullYear" == Json.bool true,
    voluntaryGkvHealthBp := field j "voluntaryGkvHealthBp",
    voluntaryGkvFundSupplementKnown := j.getObjValD "voluntaryGkvFundSupplementKnown" == Json.bool true,
    voluntaryGkvFundSupplementBp := field j "voluntaryGkvFundSupplementBp",
    voluntaryGkvMainSelfEmployment := j.getObjValD "voluntaryGkvMainSelfEmployment" == Json.bool true,
    -- SGB V §5(5): retain both confirmed values of the existing status input.
    principalSelfEmployment := match j.getObjVal? "voluntaryGkvMainSelfEmployment" with
      | .ok (.bool b) => some b | _ => none,
    voluntaryGkvEvenMonthlyIncome := j.getObjValD "voluntaryGkvEvenMonthlyIncome" == Json.bool true,
    voluntaryGkvSingleMinijob := j.getObjValD "voluntaryGkvSingleMinijob" == Json.bool true,
    voluntaryGkvPensionHealthBp := field j "voluntaryGkvPensionHealthBp",
    voluntaryGkvPensionSubsidyKnown := j.getObjValD "voluntaryGkvPensionSubsidyKnown" == Json.bool true,
    voluntaryGkvPensionSubsidyCents := field j "voluntaryGkvPensionSubsidyCents",
    voluntaryGkvCapitalExpenses := field j "voluntaryGkvCapitalExpenses",
    -- EStG §32d(2)(1): no §20(9) allowance; actual earning expenses under §9 remain deductible.
    tariffInterest := field j "tariffInterest" - max 0 (field j "tariffInterestExpenses"),
    progressionIncome :=
      let p := field j "deProgressionIncome"
      if j.getObjValD "deProgressionAssetPurchaseLoss" == Json.bool true &&
          j.getObjValD "pre2013ProgressionRule" != Json.bool true then max 0 p else p,
    disabilityDegree := max (field j "disabilityDegree") (field j "behinderungsgrad"),
    helplessOrBlind := j.getObjValD "helplessOrBlind" == Json.bool true ||
      j.getObjValD "hilflos" == Json.bool true || j.getObjValD "blind" == Json.bool true,
    vorsorgeStatedC := match j.getObjVal? "vorsorgeaufwendungen" with
      | .ok (.num n) => some (max 0 ((2 * n.mantissa * 100 + (10 : Int) ^ n.exponent) / (2 * (10 : Int) ^ n.exponent)))
      | _ => none }

def parseHousehold (j : Json) : Household :=
  let arr (k : String) : Array Json := match j.getObjVal? k with
    | .ok (.arr a) => a | _ => #[]
  let year := match j.getObjVal? "year" with | .ok v => numInt v | _ => 2025
  { id := (match j.getObjVal? "id" with | .ok (.str s) => s | .ok v => v.compress | _ => ""),
    year := year,
    adults := (arr "adults").toList.map (fun person => parseAdult (GermanMinijob.normalize year person)),
    married := (match j.getObjVal? "married" with | .ok (.bool b) => b | _ => false),
    children := (arr "children").toList.map (fun c => field c "age"),
    childAllowanceSharesPerChild := field j "childAllowanceSharesPerChild",
    interest := field j "interest", dividends := field j "dividends", capitalGains := field j "capitalGains",
    rentalIncome := field j "rentalIncome", charitable := field j "charitable",
    pensionContributions := field j "pensionContributions",
    childDisabilityPauschC := ((arr "children").toList.map fun c =>
      if field c "age" < 25 then
        ct (behindertenPauschbetrag33b (max (field c "disabilityDegree") (field c "behinderungsgrad"))
          (c.getObjValD "helplessOrBlind" == Json.bool true || c.getObjValD "hilflos" == Json.bool true ||
           c.getObjValD "blind" == Json.bool true))
      else 0).foldl (· + ·) 0 }

/-- Cents as a JSON number in euros. -/
def eur (c : Int) : Json := Json.num ⟨c, 2⟩
def whole (e : Int) : Json := Json.num ⟨e, 0⟩

def svJson (a : Adult) (s : Sv) (m : MemberResult := {}) : Json :=
  let kind := match s.kind with
    | 0 => "employee" | 1 => "minijob" | 2 => "uebergangsbereich" | 3 => "pensioner"
    | 4 => "selfEmployedVoluntaryGKV" | 6 => "voluntaryGKV" | _ => "none"
  Json.mkObj [("age", whole a.age), ("status", .str kind), ("RV", eur s.rv), ("AV", eur s.av), ("KV", eur s.kv),
    ("onPension", eur s.onPension), ("onSelfEmployment", eur s.onSelfEmployment),
    ("onVoluntaryOther", eur s.onVoluntaryOther), ("onAgriculturalPension", eur s.onAgriculturalPension),
    ("PV", eur (s.pv - s.pvKinderlos)), ("employerRV", eur s.rvEmployer), -- SGB XI §55(3): PV base only, surcharge excluded
    ("employerRV_total", eur s.erRv), ("employerAV", eur s.erAv),
    ("employerKV", eur s.erKv), ("employerPV", eur s.erPv),
    ("employerSocial", eur s.erTotal), ("totalSocial", eur (s.total + s.erTotal)),
    ("werbungskosten_19", eur m.wk19), ("einkuenfte19_wages", eur m.e19),
    ("steuerpflichtigeRente_22", eur m.steuerpflichtigeRente22), ("einkuenfte22_rente", eur m.e22),
    ("summeDerEinkuenfte", eur m.summe), ("altersentlastungsbetrag_24a", eur m.alte),
    ("gesamtbetragDerEinkuenfte", eur m.gdE), ("behindertenPauschbetrag_33b", eur m.behinderung33b)]

def unitJson (u : VUnit) (r : UnitResult) : Json :=
  Json.mkObj [
    ("joint", .bool u.joint), ("kidsCounted", whole u.kids), ("kidsWithFreibetrag", whole r.kidsFB),
    ("kinderfreibetrag_32_6", whole (u.kids * u.fbPerChild)),
    ("kinderfreibetragDeducted_32_6", whole (r.kidsFB * u.fbPerChild)),
    ("capitalInTariff_32d6", .bool r.capInTariff),
    ("summeDerEinkuenfte", eur r.summeEinkuenfte), ("altersentlastungsbetrag_24a", eur r.altersentlastung),
    ("entlastungsbetragAlleinerziehende_24b", eur r.entlastungAE), ("gesamtbetragDerEinkuenfte", eur r.gesamtbetrag),
    ("vorsorgeaufwendungen_10", eur r.vorsorge), ("sonderausgabenOther_10b_10c", eur r.sonderausgabenOther),
    ("behindertenPauschbetrag_33b", eur r.behinderung33b),
    ("einkommen", eur r.einkommen), ("zvE", whole r.zve), ("tariffTax_32a", whole r.tarif),
    ("kindergeldAddedBack_2_6", eur r.kindergeldAddBack), ("abgeltungsteuer_32d", eur r.abgeltung),
    ("festzusetzendeEinkommensteuer", eur (ct r.tarif + r.kindergeldAddBack + r.abgeltung)),
    ("soliBase_SolZG3_2", whole r.soliBase), ("soli", eur r.soli), ("kirchensteuer", eur r.kist),
    ("members", Json.arr (u.members.zipIdx.map fun ((a, s), idx) => svJson a s (r.memberResults.getD idx {})).toArray)]

def unsupportedFor (h : Household) (o : Opts) (raw : Json) : List Json :=
  let l : List String :=
    (if h.children.any (· ≥ 25) then ["children aged 25+ not counted for Kindergeld/Freibeträge (§ 32 (4))"] else [])
    ++ (if h.adults.any (fun a => a.wages > 0 && a.wages ≤ 12 * (ypFor h.year).minijobMonat &&
          !(a.minijobFlatTax || ((h.year == 2025 || h.year == 2026) && a.minijobIndividuallyTaxed))) then
          ["Minijob wages: individual or flat taxation not confirmed; personal assessment assumes flat taxation (§40a EStG)"] else [])
    ++ (if (h.year == 2025 || h.year == 2026) && h.adults.any (fun a => a.wages > 0 &&
          a.wages ≤ 12 * (ypFor h.year).minijobMonat && a.minijobFlatTax && a.minijobIndividuallyTaxed) then
          ["Minijob wages: conflicting individual and flat taxation; the explicit employer flat election is used (§§40,40a EStG)"] else [])
    ++ GermanMinijob.notes h.year (((raw.getObjValD "adults").getArr?.toOption.getD #[]).toList.filter (fun person =>
          field person "wages" > 0 && field person "wages" ≤ 12 * (ypFor h.year).minijobMonat))
    -- SGB V §§10(1),240(4); GKV Selbstzahler §§2(1),3(3): income alone
    -- does not establish family insurance or voluntary membership (2025/2026).
    ++ (if (h.year == 2025 || h.year == 2026) &&
        h.adults.any (fun a => a.selfEmployment > 0 && a.wages == 0 &&
          a.pension == 0 && !a.voluntaryGkvNoSickPay) then
          ["Health and care insurance not determined: business income alone does not establish family insurance or voluntary membership; confirmed coverage and fund rate are required"] else [])
    ++ (if h.adults.any (fun a => a.voluntaryGkvNoSickPay && (voluntaryGkvOther h a).isNone && !voluntaryGkvPensionCase h a) then
          ["Voluntary GKV not determined for the supplied rate, coverage, year or income mix"] else [])
    ++ (if h.adults.any (fun a => a.agriculturalPensionInsured &&
          (!(agriculturalPensionCase h a) || o.g || o.gSv)) then
          ["Agricultural pension not determined for the supplied year, coverage, subsidy or income mix"] else [])
    ++ (if h.adults.any (fun a => a.pension > 0 && (pensionStartFor a h.year).isNone) then
          ["Statutory pension: start year unknown or unsupported; age-65 cohort approximation, regular increases not distinguished"] else [])
    ++ (if h.adults.any (fun a => a.pension > 0 && ((pensionStartFor a h.year).any (· < h.year)) &&
          (establishedPensionFreeC a h.year).isNone) then
          ["Statutory pension: established annual exempt amount missing or outside the gross pension; cohort estimate excludes no separate regular increases"] else [])
    -- SGB V §5(5): principal activity requires the statutory overall assessment.
    ++ (if (h.year == 2025 || h.year == 2026) && h.adults.any (fun a =>
          a.wages > 0 && a.selfEmployment > 0 && a.principalSelfEmployment.isNone) then
          ["Principal self-employment status not determined from relative income; supply confirmed voluntaryGkvMainSelfEmployment status"] else [])
    ++ (if h.adults.any (·.selfEmployment ≠ 0) then
          ["self-employment as freelance § 18 (no Gewerbesteuer); RV for self-employed not modelled"] else [])
    ++ (if o.kistBp = 0 then ["Kirchensteuer not applied (pass --kist=800|900)"] else [])
    ++ (if !yearSupported h.year then ["only VZ 2022-2025 are modelled: computed with the 2025 law"] else [])
    ++ (if h.year = 2022 then ["Energiepreispauschale 2022 of the self-employed and of pensioners not modelled (employees: included)"] else [])
    ++ (if h.adults.length > 2 then ["more than two adults: each assessed as a single person"] else [])
    ++ ["Kirchensteuer as Sonderausgabe (§ 10 (1) Nr. 4) not modelled"]
  l.map Json.str

/-- 2022 Energiepreispauschale paid to the household's employees (euros). -/
def eppTotal (h : Household) (r : Result) : Int :=
  (ypFor h.year).epp * Int.ofNat ((r.units.map fun (u, _) => (u.members.filter fun (a, s) => decide (a.wages > 0) && !s.minijob).length).foldl (· + ·) 0)

def runHousehold (o : Opts) (j : Json) : Json :=
  let h := parseHousehold j
  if h.adults.isEmpty then Json.mkObj [("id", .str h.id), ("error", .str "no adults")] else
  let r := assess o h
  let pensionSubsidy := (r.units.map fun (u, _) => (u.members.map fun (_, s) => s.kvTaxFreeSubsidy).foldl (· + ·) 0).foldl (· + ·) 0
  let separate : List (String × Json) :=
    if h.married ∧ h.adults.length = 2 ∧ o.joint then
      let s := assess { o with joint := false } h
      let burden (x : Result) := x.incomeTax + x.soli + x.kist - x.kindergeldKept
      [("splittingAdvantage_vs_26a", eur (burden s - burden r))]
    else []
  Json.mkObj [
    ("id", .str h.id), ("country", .str "DE"), ("currency", .str "EUR"),
    -- Round 4 (improve-continental): EStG § 2 (6) Satz 3: "Wird das Einkommen in den Fällen des § 31 um die
    -- Freibeträge nach § 32 Absatz 6 gemindert, ist der Anspruch auf Kindergeld ... der tariflichen Einkommensteuer
    -- hinzuzurechnen": the festzusetzende Einkommensteuer includes the add-back, and the Kindergeld itself (§ 66) is
    -- paid in full. Before round 4 both were netted (add-back left out of incomeTax, the same Kindergeld left out of
    -- benefits): the net is unchanged.
    ("incomeTax", eur (r.incomeTax + r.kindergeldPaid - r.kindergeldKept)),
    ("surtaxes", Json.mkObj [("Soli", eur r.soli), ("Kirchensteuer", eur r.kist)]),
    ("localIncomeTax", whole 0),
    ("employeeSocial", eur r.employeeSocial),
    ("benefits", eur (r.kindergeldPaid + ct (eppTotal h r) + pensionSubsidy)),
    ("detail", Json.mkObj ([
      ("incomeTaxIs", .str "festzusetzende ESt (§ 2 (6): tariff after the § 31 Günstigerprüfung + the Kindergeld add-back of § 2 (6) Satz 3) + Abgeltungsteuer § 32d (1)"),
      ("kindergeldKept", eur r.kindergeldKept), ("energiepreispauschale", eur (ct (eppTotal h r))), ("kindergeldAddBack_2_6", eur (r.kindergeldPaid - r.kindergeldKept)),
      ("kindergeldPaid", eur r.kindergeldPaid), ("pensionHealthSubsidy", eur pensionSubsidy),
      ("employerSocial", eur r.employerSocial),
      ("totalSocial", eur (r.employeeSocial + r.employerSocial)),
      ("children",
        let P := ypFor h.year
        let (_, cs) := h.children.foldl (fun (rk, acc) cAge =>
          if cAge < 25 then
            let mKg := P.kgRank (rk + 1)
            (rk + 1, acc ++ [Json.mkObj [("age", whole cAge), ("kindergeldMonth_66", whole mKg),
              ("kindergeldYear", whole (12 * mKg + P.kinderbonus))]])
          else
            (rk, acc ++ [Json.mkObj [("age", whole cAge), ("kindergeldMonth_66", whole 0), ("kindergeldYear", whole 0)]])) (0, [])
        Json.arr cs.toArray),
      ("employeeSocialOnPensions", eur ((r.units.map fun (u, _) => (u.members.map fun (_, s) => s.onPension).foldl (· + ·) 0).foldl (· + ·) 0)),
      ("employeeSocialOnSelfEmployment", eur ((r.units.map fun (u, _) => (u.members.map fun (_, s) => s.onSelfEmployment).foldl (· + ·) 0).foldl (· + ·) 0)),
      ("employeeSocialOnVoluntaryOther", eur ((r.units.map fun (u, _) => (u.members.map fun (_, s) => s.onVoluntaryOther).foldl (· + ·) 0).foldl (· + ·) 0)),
      ("employeeSocialOnAgriculturalPension", eur ((r.units.map fun (u, _) => (u.members.map fun (_, s) => s.onAgriculturalPension).foldl (· + ·) 0).foldl (· + ·) 0)),
      ("units", Json.arr (r.units.map fun (u, x) => unitJson u x).toArray)] ++ separate)),
    ("unsupported", Json.arr (unsupportedFor h o j).toArray)]

partial def loop (o : Opts) (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if t.isEmpty then loop o h out else
  match Json.parse t with
  | .ok j => out.putStrLn (runHousehold o j).compress
  | .error e => out.putStrLn (Json.mkObj [("error", .str s!"bad JSON: {e}")]).compress
  out.flush
  loop o h out

/-- A decimal JSON number scaled by `10^k` and rounded (for ZKF with one decimal, KVZ with two). -/
def scaled (j : Json) (key : String) (k : Nat) : Int :=
  match j.getObjVal? key with
  | .ok v => match v.getNum? with
    | .ok n =>
      if n.exponent ≤ k then n.mantissa * (10 ^ (k - n.exponent) : Nat)
      else rndHalf n.mantissa ((10 ^ (n.exponent - k) : Nat) : Int)
    | .error _ => 0
  | .error _ => 0

/-- `--pap`: one PAP 2025 input per line (names as in the XML; ZKF, KVZ as decimals) → the PAP's outputs. -/
def runPap (j : Json) : Json :=
  let g (k : String) : Int := field j k
  let n (k : String) : Nat := (g k).toNat
  let i : Pap.In :=
    { LZZ := n "LZZ", RE4 := g "RE4", STKL := n "STKL", ZKF10 := scaled j "ZKF" 1,
      KRV := n "KRV", KVZbp := scaled j "KVZ" 2, PKV := n "PKV", PKPV := g "PKPV", PVS := n "PVS", PVZ := n "PVZ",
      PVA := g "PVA", R := n "R", ALTER1 := n "ALTER1", AJAHR := g "AJAHR", LZZFREIB := g "LZZFREIB",
      LZZHINZU := g "LZZHINZU" }
  let o := Pap.run i
  Json.mkObj [("id", match j.getObjVal? "id" with | .ok v => v | _ => .null),
    ("LSTLZZ", whole o.LSTLZZ), ("SOLZLZZ", whole o.SOLZLZZ), ("BK", whole o.BK), ("VFRB", whole o.VFRB),
    ("WVFRB", whole o.WVFRB), ("VKVLZZ", whole o.VKVLZZ), ("ZVEc", whole o.ZVEc), ("LSTJAHR", whole o.LSTJAHR),
    ("JBMG", whole o.JBMG), ("VSP", whole o.VSP)]

partial def loopPap (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    match Json.parse t with
    | .ok j => out.putStrLn (runPap j).compress
    | .error e => out.putStrLn (Json.mkObj [("error", .str s!"bad JSON: {e}")]).compress
  loopPap h out

def legacyMain (args : List String) : IO Unit := do
  let kist : Int := (args.filterMap fun a =>
    if a.startsWith "--kist=" then (a.drop 7).toString.toInt? else none).headD 0
  let compat := args.contains "--gettsim-compat"
  let o : Opts :=
    { kistBp := kist, joint := !args.contains "--separate",
      perChild := !(compat || args.contains "--all-children-together" || args.contains "--oecd"),
      opt32d6 := !(compat || args.contains "--no-32d6"), g := compat,
      gTariff := args.contains "--g-tariff", gVors := args.contains "--g-vors", gAlte := args.contains "--g-alte",
      gSv := args.contains "--g-sv" }
  let files := args.filter fun a => !a.startsWith "--"
  let out ← IO.getStdout
  let input ← match files with
    | f :: _ => do let h ← IO.FS.Handle.mk f .read; pure (IO.FS.Stream.ofHandle h)
    | [] => IO.getStdin
  if args.contains "--pap" then loopPap input out else loop o input out

end DeTax26R
