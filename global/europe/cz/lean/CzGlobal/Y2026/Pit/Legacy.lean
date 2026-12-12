import Lean.Data.Json
import CzTax.GiftReceipts
import CzGlobal.Y2026.Pit.Withholding
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `CzTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace CzTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace CzTax26R
/-!
# `cztax`: canonical households (JSONL) in, contract outputs (JSONL) out

    cztax [--oecd] [households.jsonl]      (stdin when no file is given; --oecd = the convention mode of the tests:
    the OECD's unrounded annual arithmetic, `Household.oecd`; without it the statute)

Input: the shared contract's household (`cmp/shared/CONTRACT.md`). Czech-only optional fields:
* per adult: `czSelfReceipts` (§ 7 receipts; expenses then at `czExpenseRate` % of them, § 7 odst. 7: 80/60/40/30,
  default 60), `czRegime` ("standard" | "pausal" | "sro"), `czPausalBand` (1–3; default the lowest eligible),
  `czSroSalary` (the owner's wage from the s.r.o.), `czStateInsured` (bool; default: pensioners, 65+, and the lower
  earner of a household with a child under 7), `czDppMonthly` (a DPP paid every month), `czDppInReturn`;
* per household: `czChildClaimants` (explicit adult index per child, § 35c odst. 9; see Household for the default), `czMortgageInterest`
  (§ 15 odst. 3), `czShortGains` (§ 10 gains on securities held ≤ 3 years), `czCoopPct` (§ 13: percent of adult 0's § 7 income given to a cooperating spouse), `czDeductionsBy` (adult claiming the § 15 items, default 0), `czPridavekMonths` (months of
  přídavek na dítě under ZSSP §§ 17–18; 2026: default and at most 6, the old allowance being paid to 30 June 2026 at the latest,
  zákon č. 152/2025 Sb. čl. XIV bod 1; the dávka státní sociální pomoci that replaces it is not modelled).
Output: one object per line, in the same order.
-/

open Lean CzTax26

def numToInt (n : JsonNumber) : Int := n.mantissa / (10 ^ n.exponent : Nat)

def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | .ok (.num n) => toString (numToInt n)
  | _ => d

def jArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

def parseRegime (s : String) : Regime :=
  if s == "pausal" then .pausal else if s == "sro" then .sro else .standard

def parseHousehold (j : Json) : Household :=
  { id := jStr j "id", year := TaxKernel.K.«year».int j 2025,
    adults := (jArr j "adults").toList.zipIdx.map fun (a, person) =>
      { age := TaxKernel.K.«age».int a 40, wages := TaxKernel.K.«wages».int a, selfEmployment := TaxKernel.K.«selfEmployment».int a,
        taxableCashGifts := CzTax.GiftReceipts.taxableFor j a person (TaxKernel.K.«year».int j 2026),
        disposalBase := max 0 (TaxKernel.K.«czDisposalBase».int a), disposalReceipts := max 0 (TaxKernel.K.«czDisposalReceipts».int a),
        pension := TaxKernel.K.«pension».int a, selfReceipts := TaxKernel.K.«czSelfReceipts».int a, expenseRate := TaxKernel.K.«czExpenseRate».int a 60,
        regime := parseRegime (jStr a "czRegime" "standard"), pausalBand := TaxKernel.K.«czPausalBand».nat a,
        sroSalary := TaxKernel.K.«czSroSalary».int a,
        stateInsured := (match a.getObjVal? TaxKernel.K.«czStateInsured».name with
          | .ok (.bool b) => some b
          | _ => none),
        dppMonthly := TaxKernel.K.«czDppMonthly».int a, dppInReturn := jBool a "czDppInReturn" },
    married := jBool j "married",
    children := (jArr j "children").toList.map fun c => { age := TaxKernel.K.«age».int c },
    interest := TaxKernel.K.«interest».int j, dividends := TaxKernel.K.«dividends».int j, capitalGains := TaxKernel.K.«capitalGains».int j,
    rentalIncome := TaxKernel.K.«rentalIncome».int j, charitable := TaxKernel.K.«charitable».int j,
    pensionContributions := TaxKernel.K.«pensionContributions».int j,
    mortgageInterest := TaxKernel.K.«czMortgageInterest».int j, deductionsBy := TaxKernel.K.«czDeductionsBy».nat j,
    childClaimants := (jArr j "czChildClaimants").toList.map (fun x =>
      match x with
      | .num n => (numToInt n).toNat
      | _ => 0),
    -- NVG (2026-11-25): zákon č. 152/2025 Sb. čl. XIV bod 1: a přídavek na dítě granted under the law in force before
    -- 1.10.2025 "se vyplácí příjemci ve stejné výši" (a) "do 30. června 2026, je-li do 31. prosince 2025" an application for
    -- the dávka státní sociální pomoci filed, (b) otherwise to 31.12.2025: at most six months of 2026
    pridavekMonths := min 6 (TaxKernel.K.«czPridavekMonths».int j 6),
    -- 151/2025 § 91 odst. 1: absent = every month the law allows (Household.compute)
    superdavkaMonths := (match j.getObjVal? TaxKernel.K.«czSuperdavkaMonths».name with
      | .ok _ => some (TaxKernel.K.«czSuperdavkaMonths».int j)
      | _ => none),
    coopPct := TaxKernel.K.«czCoopPct».int j,
    shortGains := TaxKernel.K.«czShortGains».int j,
    dpsStateBonus := jBool j "czDpsStateBonus",
    dpsPayout := TaxKernel.K.«czDpsPayout».int j,
    dpsPaidContributions := TaxKernel.K.«czDpsPaidContributions».int j }

def ji (i : Int) : Json := toJson i

def regimeStr : Regime → String
  | .standard => "standard"
  | .pausal => "pausal"
  | .sro => "sro"

def personJson (p : PersonOut) : Json :=
  Json.mkObj [
    ("regime", Json.str (regimeStr p.regime)), ("pausalBand", ji p.pausalBand),
    ("seProfit_dilciZaklad7", ji p.seProfit),
    ("taxBase_zakladDane", ji p.tax.base), ("deductions_nezdanitelneCasti15", ji p.tax.deductions),
    ("roundedBase16", ji p.tax.roundedBase), ("tax16", ji p.tax.tax16),
    ("slevy35ba", ji p.tax.slevy), ("childSleva35c", ji p.tax.childSleva), ("bonus35c", ji p.tax.bonus),
    ("childCreditLost", ji p.tax.bonusLost), ("pit", ji p.pit),
    ("social_socialniPojisteni", ji p.social), ("health_zdravotniPojisteni", ji p.health),
    ("sro", Json.mkObj [("cit21", ji p.sroCit), ("dividend", ji p.sroDividend), ("dividendTax15", ji p.sroDivTax),
      ("employerContributions", ji p.sroEmployer), ("ownHealth3b", ji p.sroOwnHealth)]),
    ("personalHealth3b", ji p.personalHealth3b), ("netForBenefit", ji p.netForBenefit)]

def resultJson (h : Household) (r : Result) : Json :=
  Json.mkObj [
    ("id", Json.str h.id), ("country", Json.str "CZ"), ("currency", Json.str "CZK"),
    ("incomeTax", ji r.incomeTax),
    ("surtaxes", Json.mkObj []),
    ("localIncomeTax", ji 0),
    ("employeeSocial", ji r.employeeSocial),
    ("benefits", ji r.benefits),
    ("detail", Json.mkObj [
      ("taxYear", Json.str (if h.year == 2026 then "zdaňovací období 2026 (calendar year), ZDP 586/1992 Sb. as in force 2026"
        else "zdaňovací období 2025 (calendar year), ZDP 586/1992 Sb. as in force 2025")),
      ("persons", Json.arr (r.persons.map personJson).toArray),
      ("withheld36", ji r.withheld),
      ("pridavekNaDite", Json.mkObj ([("eligible", toJson r.pridavekEligible),
        ("familyNetMonthly", ji r.familyNetMonthly), ("zivotniMinimumRodiny", ji r.zmFamily),
        ("limit3_4", ji (r.zmFamily * 340 / 100))] ++ (if h.year == 2022 then
          [("meansTestMonths", toJson r.meansTestMonths), ("limitMonth", ji (if h.june30 then 6 else 1))] else []))),
      ("notes", Json.arr (r.notes.map Json.str).toArray)]),
    ("unsupported", Json.arr #[Json.str "ZTP/P and invalidity slevy", Json.str "state-insured status beyond the default rule (job seekers, students): use czStateInsured",
      Json.str "foreign income", Json.str "loss carry-forward (§ 34)"])]

def runLine (oecd : Bool) (line : String) (june30 noSk : Bool := false) : String :=
  match Json.parse line with
  | .error e => (Json.mkObj [("error", Json.str e)]).compress
  | .ok j =>
    let h := { parseHousehold j with oecd := oecd, june30 := june30, noSkolkovne := noSk }
    (resultJson h (compute h)).compress

partial def loop (oecd : Bool) (inp : IO.FS.Stream) (out : IO.FS.Stream) (june30 noSk : Bool := false) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then out.putStrLn (runLine oecd t june30 noSk)
  loop oecd inp out june30 noSk

def legacyMain (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let oecd := args.contains "--oecd"
  -- EUROMOD-grid convention flags (round 15): --june30, --no-skolkovne (see Household.june30 / noSkolkovne)
  let june30 := args.contains "--june30"
  let noSk := args.contains "--no-skolkovne"
  match args.filter (fun a => a != "--oecd" && a != "--june30" && a != "--no-skolkovne") with
  | [] => loop oecd (← IO.getStdin) out june30 noSk; return 0
  | ["--wh", lo, hi, step, kids] =>
    -- withholding scan: monthly wage from lo to hi by step; prints m, yearly zálohy net of bonuses, annual tax
    let k := kids.toInt!
    let mut m := lo.toInt!
    while m ≤ hi.toInt! do
      out.putStrLn s!"{m}	{yearWithheld m k}	{annualTax m k}	{settlement m k}"
      m := m + step.toInt!
    return 0
  | [f] =>
    let h ← IO.FS.Handle.mk f .read
    loop oecd (IO.FS.Stream.ofHandle h) out
    return 0
  | _ => IO.eprintln "usage: cztax [--oecd] [households.jsonl]"; return 2

end CzTax26R
