import Lean.Data.Json
import JpGlobal.Y2026.Pit.Household
import JpTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `JpTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace JpTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace JpTax26R
/-!
# `jptax`: canonical households (JSONL) in, contract outputs (JSONL) out

    jptax [households.jsonl]      (stdin when no file is given)

Input: the shared contract's household (`cmp/shared/CONTRACT.md`). Japan-only optional fields: `children[].wages`
(a child's salary, for the 扶養 walls), `jpDividends` ("separate" = 確定申告不要, the default; "aggregate" = 総合課税
with 配当控除), `jpSingleParentSex` ("F", the default, or "M"), `jpSpouseClaimant` ("best", the default: the spouse
whose claim gives the couple the lower tax; "higher" or "lower": the spouse with the larger or smaller 合計所得金額). Output: one object per line, in the same order.
-/

open Lean JpTax26

def numToInt (n : JsonNumber) : Int := n.mantissa / (10 ^ n.exponent : Nat)

def jInt (j : Json) (k : String) (d : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numToInt n
  | _ => d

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

def parseHousehold (j : Json) : Household :=
  { id := jStr j "id", year := TaxKernel.K.«year».int j 2025,
    adults := (jArr j "adults").toList.map fun a =>
      { age := TaxKernel.K.«age».int a 40, wages := TaxKernel.K.«wages».int a, selfEmployment := TaxKernel.K.«selfEmployment».int a,
        pension := TaxKernel.K.«pension».int a, rentalIncome := TaxKernel.K.«rentalIncome».int a, employmentBusinessClass := jStr a "jpEmploymentBusinessClass",
        employmentInsuranceStatus := EmpInsStatus.ofString (jStr a "jpEmploymentInsuranceStatus"),
        weeklyHours := TaxKernel.K.«weeklyWorkHours».int a 40, employerInsuredStaff := TaxKernel.K.«employerInsuredStaff».int a 51,
        student := jBool a "student" },
    married := jBool j "married",
    children := (jArr j "children").toList.map fun c => { age := TaxKernel.K.«age».int c, wages := TaxKernel.K.«wages».int c },
    interest := TaxKernel.K.«interest».int j, dividends := TaxKernel.K.«dividends».int j, capitalGains := TaxKernel.K.«capitalGains».int j,
    rentalIncome := TaxKernel.K.«rentalIncome».int j, charitable := TaxKernel.K.«charitable».int j,
    pensionContributions := TaxKernel.K.«pensionContributions».int j,
    aggregateDividends := jStr j "jpDividends" "separate" == "aggregate",
    declaredDividends := jStr j "jpDividends" "separate" == "declared",
    declaredGains := jStr j "jpGains" "withheld" == "declared",
    singleParentMother := jStr j "jpSingleParentSex" "F" != "M",
    taxSpouseEquivalent := jBool j "jpTaxSpouseEquivalentConfirmed",
    spouseClaimant := SpouseClaimant.ofString (jStr j "jpSpouseClaimant" "best"),
    residentTaxClaimants := (jArr j "children").toList.map fun child =>
      (child.getObjVal? TaxKernel.K.«jpResidentTaxClaimantIndex».name >>= Lean.Json.getNat?).toOption.filter (· < 2),
    healthPrefecture := HealthPrefecture.ofString (jStr j "jpHealthPrefecture"),
    fullTimeOfficer := jBool j "jpFullTimeOfficer" }

def ji (i : Int) : Json := toJson i

def personJson (p : PersonIn) (o : PersonOut) (s : SocialOut) : Json :=
  Json.mkObj [
    ("age", ji p.age), ("wages", ji p.wages),
    ("salaryIncome_kyuyoShotoku", ji o.kyuyo),
    ("incomeAdjustment_shotokuKingakuChoseiKojo", ji o.adjust),
    ("pensionIncome_nenkinZatsuShotoku", ji o.nenkin),
    ("totalIncome_gokeiShotoku", ji (o.sogo + p.retirementForBasic)),
    ("deductions", Json.mkObj [
      ("social_shakaiHokenryo", ji o.dSocial), ("ideco_shokiboKyosai", ji o.dIdeco),
      ("donations_kifukin", ji o.dKifukin), ("singleParent_hitorioya", ji o.dHitorioya),
      ("spouse_haigusha", ji o.dHaigusha), ("spouseSpecial_haigushaTokubetsu", ji o.dTokubetsu),
      ("dependants_fuyo", ji o.dFuyo), ("specifiedRelative_tokuteiShinzoku", ji o.dTokuteiShinzoku),
      ("basic_kiso", ji o.dKiso)]),
    ("taxableIncome_kazeiSoShotoku", ji o.taxable),
    ("taxBeforeCredits_sanshutsuZei", ji o.sanshutsu),
    ("dividendCredit_haitoKojo", ji o.haito),
    ("incomeTax_kijunShotokuZei", ji o.kijun),
    ("minimumTax_41no19", ji o.minTax),
    ("declaredSeparateTaxable", ji o.declTaxable),
    ("reconstructionTax_fukko", ji o.fukko),
    ("nationalPayableRounded100", ji o.national),
    ("local", Json.mkObj [
      ("deductions", ji o.loc.deductions), ("taxable_kazeiSoShotoku", ji o.loc.base),
      ("prefectural4pct_raw", ji o.loc.prefRaw), ("municipal6pct_raw", ji o.loc.muniRaw),
      ("adjustmentCredit_choseiKojo_pref", ji o.loc.choseiPref),
      ("adjustmentCredit_choseiKojo_muni", ji o.loc.choseiMuni),
      ("incomeLevy_shotokuwari_pref", ji o.loc.pref), ("incomeLevy_shotokuwari_muni", ji o.loc.muni),
      ("perCapita_kintowari", ji (o.loc.kintoPref + o.loc.kintoMuni)),
      ("forestEnvironmentTax_shinrin", ji o.loc.shinrin)]),
    ("social", Json.mkObj [
      ("standardMonthly_health", ji s.kenpoStd), ("standardMonthly_pension", ji s.kouseiStd),
      ("health_kenkoKaigo", ji s.health), ("pension_kouseiNenkin", ji s.pension), ("employment_koyo", ji s.koyo)])]

def resultJson (h : Household) (r : Result) : Json :=
  Json.mkObj [
    ("id", Json.str h.id), ("country", Json.str "JP"), ("currency", Json.str "JPY"),
    ("incomeTax", ji r.incomeTax),
    ("surtaxes", Json.mkObj [("復興特別所得税", ji r.fukkoTotal)]),
    ("localIncomeTax", ji r.localTax),
    ("employeeSocial", ji r.employeeSocial),
    ("benefits", ji r.benefits),
    ("detail", Json.mkObj [
      ("taxYear", Json.str (if h.year == 2026 then "令和8年分 (2026); 住民税 = 令和9年度 tax on 2026 income, Tokyo special wards"
        else "令和7年分 (2025); 住民税 = 令和8年度 tax on 2025 income, Tokyo special wards")),
      ("persons", Json.arr (r.persons.map (fun (p, o, s) => personJson p o s)).toArray),
      ("separateTaxation", Json.mkObj [
        ("national15pct", ji r.sepNational), ("reconstruction0315pct", ji r.sepFukko), ("local5pct", ji r.sepLocal),
        ("dividends", Json.str (if h.aggregateDividends then "aggregate (総合課税)"
          else if h.declaredDividends then "declared (申告分離課税)" else "separate (確定申告不要)")),
        ("gains", Json.str (if h.declaredGains then "declared (申告分離課税)" else "withheld (特定口座, 確定申告不要)"))]),
      ("childAllowance_jidoTeate", ji (r.benefits - r.fuyoTeate)),
      ("childRearingAllowance_jidoFuyoTeate", ji r.fuyoTeate),
      ("idecoIgnored", ji r.idecoIgnored)]),
    ("unsupported", Json.arr (r.unsupported.map Json.str).toArray)]

def runLine (oecd : Bool) (line : String) : String :=
  match Json.parse line with
  | .error e => (Json.mkObj [("error", Json.str e)]).compress
  | .ok j =>
    if TaxKernel.K.«year».int j == 2026 then -- 所得税法86条1項1号: select the annual household rules (令和8年分「六十二万円」).
      let h := { parseHousehold j with oecd := oecd }
      (resultJson h (compute h)).compress
    else
      let h := { _root_.parseHousehold j with oecd := oecd }
      (_root_.resultJson h (JpTax.compute h)).compress

partial def loop (oecd : Bool) (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then out.putStrLn (runLine oecd t)
  loop oecd inp out

/-- `jptax --premium health|kaigo|pension <報酬月額>` (tests round 2: the 協会けんぽ 東京 保険料額表 from March 2025 as a
dataset): the employee half (折半額) of one month, exactly, in yen with two decimals: 標準報酬月額 (健康保険法第40条,
厚生年金保険法第20条) × 9.91 % (健康保険), 11.50 % (with 介護) or 18.3 % (厚生年金), halved (健康保険法第161条第1項,
厚生年金保険法第82条第1項). The table prints the same exact half; payroll rounding (50銭) is not applied here. -/
def premiumCli (kind : String) (pay : Int) : Option Int :=
  if kind == "health" then some (kenpoStd (12 * pay) * 9910 / 2000)
  else if kind == "kaigo" then some (kenpoStd (12 * pay) * 11500 / 2000)
  else if kind == "pension" then (if pay < 83000 then none else some (kouseiStd (12 * pay) * 18300 / 2000))
  else none

def hundredths (c : Int) : String :=
  let r := c % 100
  s!"{c / 100}." ++ (if r < 10 then "0" else "") ++ toString r

/-- `jptax [--oecd] [households.jsonl]`. `--oecd` is the convention mode of the tests (`Household.oecd`): the OECD's
flat social-insurance rates and its 給与所得 formula; without it every household is computed under the statute;
`jptax --premium …` is the premium-table mode above. -/
def legacyMain (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let oecd := args.contains "--oecd"
  match args with
  | ["--premium", k, p] =>
    match premiumCli k p.toInt! with
    | some c => IO.println (hundredths c); return 0
    | none => IO.eprintln "usage: jptax --premium health|kaigo|pension <monthly pay>"; return 2
  | _ =>
  match args.filter (· != "--oecd") with
  | [] => loop oecd (← IO.getStdin) out; return 0
  | [f] =>
    let h ← IO.FS.Handle.mk f .read
    loop oecd (IO.FS.Stream.ofHandle h) out
    return 0
  | _ => IO.eprintln "usage: jptax [--oecd] [households.jsonl]"; return 2

end JpTax26R
