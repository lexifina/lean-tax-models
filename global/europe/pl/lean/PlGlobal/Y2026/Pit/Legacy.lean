import Lean.Data.Json
import PlGlobal.Y2026.Pit.Withholding
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `PlTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace PlTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace PlTax26R
/-!
# `pltax`: canonical households (JSONL) in, contract outputs (JSONL) out

    pltax [households.jsonl]      (stdin when no file is given)

Input: the shared contract's household (`cmp/shared/CONTRACT.md`). Poland-only optional fields, per adult:
`plRegime` ("skala" default, "liniowy", "ryczalt"), `plZus` ("standard" default, "preferential", "none"),
`plSeSickness` (false unless elected under SUS art. 11 ust. 2),
`plRyczaltBp` (ryczałt rate in basis points, default 1200), `plSeRevenue` (business revenue, default = selfEmployment),
`plSex` ("M" default, "F"; pkt 154 age), `plCommuter` (art. 22 ust. 2 pkt 3), `plReturning` (pkt 152). Per household:
`plRentalOnePerson` (ryczałt art. 12 ust. 6 statement), `plFiling` ("best" default, "separate", "joint").
Output: one object per line, in the same order; amounts in whole złoty.
-/

open Lean PlTax26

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
  if s == "liniowy" then .liniowy else if s == "ryczalt" || s == "ryczałt" then .ryczalt else .skala

def parseZus (s : String) : ZusKind :=
  if s == "preferential" then .preferential else if s == "none" then .none else .standard

def parseHousehold (j : Json) : Household :=
  { id := jStr j "id", year := TaxKernel.K.«year».int j 2025,
    adults := (jArr j "adults").toList.map fun a =>
      { age := TaxKernel.K.«age».int a 40, wages := TaxKernel.K.«wages».int a,
        pitOnlyEmploymentBenefit := TaxKernel.K.«plPitOnlyEmploymentBenefit».int a,
        hasTerminationPayment := TaxKernel.K.«terminationPayment».int a > 0,
        health83MonthlyCarOnly := jBool a "plHealth83MonthlyCarOnly", se := TaxKernel.K.«selfEmployment».int a,
        seRevenue := (match a.getObjVal? TaxKernel.K.«plSeRevenue».name with
          | .ok _ => TaxKernel.K.«plSeRevenue».int a
          | .error _ => TaxKernel.K.«businessRevenue».int a), pension := TaxKernel.K.«pension».int a,
        regime := parseRegime (jStr a "plRegime" "skala"), zus := parseZus (jStr a "plZus" "standard"), zusAuto := jStr a "plZus" "" == "",
        seSickness := jBool a "plSeSickness",
        sePensionSocialElection := jBool a "plSePensionSocialElection",
        seRevenueKnown := (match a.getObjVal? TaxKernel.K.«plSeRevenue».name with
          | .ok _ => true
          | .error _ => (match a.getObjVal? TaxKernel.K.«businessRevenue».name with | .ok _ => true | .error _ => false)),
        seActive := jStr a "businessActivity" "" != "" && !jBool a "businessSuspended" && !jBool a "plBusinessSuspended",
        ryczaltBp := TaxKernel.K.«plRyczaltBp».int a ryczaltDefaultBp, female := jStr a "plSex" "M" == "F",
        commuter := jBool a "plCommuter", returning := jBool a "plReturning" },
    married := jBool j "married",
    children := (jArr j "children").toList.map fun c => TaxKernel.K.«age».int c,
    interest := TaxKernel.K.«interest».int j, dividends := TaxKernel.K.«dividends».int j, capitalGains := TaxKernel.K.«capitalGains».int j,
    rentalIncome := TaxKernel.K.«rentalIncome».int j, charitable := TaxKernel.K.«charitable».int j,
    pensionContributions := TaxKernel.K.«pensionContributions».int j,
    rentalOnePerson := jBool j "plRentalOnePerson", filing := PlFiling.ofString (jStr j "plFiling" "best") }

def ji (i : Int) : Json := toJson i
/-- grosze to złoty with two decimals, as a JSON number. -/
def jg (g : Int) : Json :=
  let s := if g < 0 then "-" else ""
  let a := g.natAbs
  let c := a % 100
  match Json.parse (s ++ toString (a / 100) ++ "." ++ (if c < 10 then "0" else "") ++ toString c) with
  | .ok v => v
  | .error _ => ji (zl g)

def personJson (x : Stage2) : Json :=
  let s := x.s
  Json.mkObj [
    ("age", ji s.p.age), ("wages", ji s.p.wages), ("selfEmployment", ji s.p.se), ("pension", ji s.p.pension),
    ("regime", Json.str s.p.regime.name),
    ("zus", Json.mkObj [("emerytalne", jg s.emp.emerytalne), ("rentowe", jg s.emp.rentowe),
      ("chorobowe", jg s.emp.chorobowe), ("employeeTotal", jg s.emp.total),
      ("subkontoEmployeeHalf_OECDexcluded", jg s.emp.subkonto),
      ("selfEmployedSocial", jg s.seSocial), ("funduszPracy", jg s.seFP)]),
    ("health_skladkaZdrowotna", Json.mkObj [("employee", jg s.emp.health), ("selfEmployed", jg s.seHealth),
      ("pension", jg s.pensionHealth)]),
    ("exempt_art21_148_152_154", Json.mkObj [("wages", jg s.exemptW), ("business", jg s.exemptS)]),
    ("kosztyUzyskania_art22", jg s.kup),
    ("dochodSkala", jg s.skalaIncome), ("socialDeducted_art26_1_2_2a", jg s.socialDed),
    ("ikze_art26_1_2b", jg (x.ikzeSkala + x.ikzeFlat)), ("gifts_art26_1_9", jg x.gift),
    ("podstawaSkala", ji x.baseZl), ("podstawaFlat", ji x.flatBaseZl), ("flatTax", jg x.flatTax),
    ("liniowyHealthDeducted", jg s.liniowyHealthDed),
    ("art27f_9_contributions", jg s.refundContrib), ("art27f_2a_income", jg s.childIncome),
    ("withheld_art32_PIT2", ji (if s.p.wages > 0 then withheld s.p else 0))]

def resultJson (h : Household) (r : Result) : Json :=
  Json.mkObj [
    ("id", Json.str h.id), ("country", Json.str "PL"), ("currency", Json.str "PLN"),
    ("incomeTax", ji r.incomeTax),
    ("surtaxes", Json.mkObj []),
    ("localIncomeTax", ji 0),
    ("employeeSocial", ji r.employeeSocial),
    ("benefits", ji r.benefits),
    ("detail", Json.mkObj [
      ("taxYear", Json.str (if h.year = 2026 then "2026 (calendar year); PIT t.j. Dz.U. 2026 poz. 592"
        else "2025 (calendar year); PIT t.j. Dz.U. 2025 poz. 163")),  -- Y2026
      ("filing", Json.str r.filing),
      ("taxScale_art27", jg r.skalaTax), ("childRelief_art27f", jg r.relief),
      ("childReliefDeducted", jg r.reliefUsed), ("childReliefPaidOut_art27f_8", jg r.reliefRefund),
      ("skalaNet", jg r.skalaNet), ("liniowyRyczaltTax", jg r.flatTaxes),
      ("interestDividends_art30a", jg r.investTax), ("gains_art30b", jg r.gainsTax),
      ("rentalRyczalt", jg r.rentalTax),
      ("benefit800plus", ji r.benefit800), ("dobryStart", ji r.dobryStartTotal),
      ("persons", Json.arr (r.persons.map personJson).toArray)]),
    ("unsupported", Json.arr (r.unsupported.map Json.str).toArray)]

def runLine (line : String) (fy : Bool := false) : String :=
  match Json.parse line with
  | .error e => (Json.mkObj [("error", Json.str e)]).compress
  | .ok j =>
    let h := { parseHousehold j with fyStart := fy }
    (resultJson h (compute h)).compress

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) (fy : Bool := false) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then out.putStrLn (runLine t fy)
  loop inp out fy

def legacyMain (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  -- `--fy-start`: Eurostat earn_net ESMS 3.4 convention (parameters at the start of the fiscal year); never the default
  let fy := args.contains "--fy-start"
  match args.filter (· != "--fy-start") with
  | [] => loop (← IO.getStdin) out fy; return 0
  | [f] =>
    let h ← IO.FS.Handle.mk f .read
    loop (IO.FS.Stream.ofHandle h) out fy
    return 0
  | _ => IO.eprintln "usage: pltax [--fy-start] [households.jsonl]"; return 2

end PlTax26R
