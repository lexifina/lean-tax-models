import Lean.Data.Json
import UkGlobal.Y2026.Pit.Household
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `UkTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace UkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace UkTax26R
/-!
# `uktax`: canonical households in, contract outputs out (JSON Lines)

    uktax [--literal | --oecd] [households.jsonl]   (stdin when no file is given)

One output line per input line, in order. Money is printed in pounds with pence (two decimals). `--literal` reads
ITA 2007 s. 12B(8) and FA 2004 s. 192(4) literally (see `Rates.lean`); the default is HMRC's reading. `--oecd`
applies the OECD Taxing Wages conventions (`Reading.oecd`: child benefit for 365/7 weeks, a continuous HICBC);
statute mode (no flag) is the headline.
-/

open Lean UkTax26

/-- A JSON number as a whole number (rounded down if it has a fraction). -/
def numToInt (n : JsonNumber) : Int := n.mantissa / (10 ^ n.exponent : Nat)

def getB (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok v => match v.getBool? with | .ok b => b | .error _ => false
  | .error _ => false

def getS (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok v => match v.getStr? with
    | .ok s => s
    | .error _ => v.compress
  | .error _ => ""

def getArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok v => match v.getArr? with | .ok a => a | .error _ => #[]
  | .error _ => #[]

/-- `adults[].resident = false`: not UK resident for the tax year; absent = resident. -/
def nonResidentOf (a : Json) : Bool := (a.getObjValAs? Bool "resident").toOption == some false

/-- ITA 2007 s. 56(3)(za): "a national of the United Kingdom or a national of an EEA state" (input `national`, or
`nationality` as ISO 3166 alpha-2: the United Kingdom, the 27 EU states, Iceland, Liechtenstein, Norway). -/
def s56Of (a : Json) : Bool :=
  (a.getObjValAs? Bool "national").toOption == some true ||
  ["GB", "UK", "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "EL", "HU", "IE",
   "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains
    ((a.getObjValAs? String "nationality").toOption.getD "").toUpper

/-- model review, 2 Dec 2026 (LEAD-UK-874): who pays the household's interest. -/
def interestByCompanyOf (j : Json) : Bool :=
  (match j.getObjVal? TaxKernel.K.«incomePayers».name with
   | .ok o => (match o.getObjVal? TaxKernel.K.«interest».name with
     | .ok f => (f.getObjValAs? String "payer").toOption == some "company"
     | _ => false)
   | _ => false) || (j.getObjValAs? String "interestPayer").toOption == some "company"

def parseHousehold (j : Json) : Household :=
  { id := getS j "id"
    year := (TaxKernel.K.«year».nat j 2025)
    adults := (getArr j "adults").toList.map fun a =>
      { age := (TaxKernel.K.«age».nat a 40), wages := TaxKernel.K.«wages».int a, selfEmployment := TaxKernel.K.«selfEmployment».int a,
        pension := TaxKernel.K.«pension».int a, blind := getB a "blind",
        nonResident := nonResidentOf a, s56Condition := s56Of a }
    married := getB j "married"
    children := (getArr j "children").toList.map fun c => (TaxKernel.K.«age».nat c 0)
    interest := TaxKernel.K.«interest».int j, dividends := TaxKernel.K.«dividends».int j, capitalGains := TaxKernel.K.«capitalGains».int j,
    interestByCompany := interestByCompanyOf j,
    investmentTo := (match j.getObjVal? TaxKernel.K.«investmentTo».name with
      | .ok (.num n) => if n.mantissa == 1 && n.exponent == 0 then 1 else if n.mantissa == 2 && n.exponent == 0 then 2 else 0
      | _ => 0),
    rentalIncome := TaxKernel.K.«rentalIncome».int j, charitable := TaxKernel.K.«charitable».int j,
    pensionContributions := TaxKernel.K.«pensionContributions».int j,
    scottish := (getS j "region").toLower == "scotland"
    cbStated := if (match j.getObjVal? TaxKernel.K.«childBenefitClaimed».name with | .ok (.bool false) => false | _ => true) then
        (match j.getObjVal? TaxKernel.K.«childBenefit».name with
         | .ok (.num n) => (2 * n.mantissa * 100 + (10 : Int) ^ n.exponent) / (2 * (10 : Int) ^ n.exponent)
         | _ => -1)
      else 0 }

/-- Pence as a JSON number of pounds with two decimals. -/
def money (p : Int) : Json := Json.num { mantissa := p, exponent := 2 }

def chargedJson (c : Charged) : Json := Json.mkObj [
  ("nonSavingsBasic", money c.nsBasic), ("nonSavingsHigher", money c.nsHigher),
  ("nonSavingsAdditional", money c.nsAdditional), ("savingsStartingRate", money c.savStarting),
  ("savingsNilRate", money c.savNil), ("savingsBasic", money c.savBasic), ("savingsHigher", money c.savHigher),
  ("savingsAdditional", money c.savAdditional), ("dividendNilRate", money c.divNil),
  ("dividendOrdinary", money c.divOrdinary), ("dividendUpper", money c.divUpper),
  ("dividendAdditional", money c.divAdditional), ("savingsAllowance", money c.psa)]

def personJson (x : Person) (r : PersonResult) : Json := Json.mkObj [
  ("age", Json.num (JsonNumber.fromInt (x.age : Int))),
  ("totalIncome", money r.totalIncome), ("netIncome", money r.netIncome),
  ("adjustedNetIncome", money r.ani), ("giftAidGross", money r.grossGift),
  ("pensionContributionsRelieved", money r.rasRelieved),
  ("personalAllowance", money (gbp r.pa)), ("blindPersonsAllowance", money (gbp r.bpa)),
  ("deductedSteps2and3", money r.deducted), ("step3Income", money r.t),
  ("basicRateLimit", money r.limits.brl), ("higherRateLimit", money r.limits.hrl),
  ("bandsExtendedForPension", Json.bool r.rasExtends),
  ("charged", chargedJson r.ch),
  ("taxAtStep5", money (ticksToPence r.tax5)),
  ("marriageAllowanceReduction", money (ticksToPence r.maReduction)),
  ("marriedCouplesAllowanceReduction", money (ticksToPence r.mcaUsed)),
  ("giftAidCharge", money (ticksToPence r.giftAidCharge)),
  ("liability", money (ticksToPence r.liability)),
  ("reliefAtSource", money (ticksToPence r.rasRelief)),
  ("cgtTaxableGains", money r.cgtTaxable), ("capitalGainsTax", money (ticksToPence r.cgt)),
  ("class1", money (ticksToPence r.class1)), ("class4", money (ticksToPence r.class4))]

def outputJson (h : Household) (o : HouseholdResult) : Json :=
  let liab := sumBy o.results fun r => ticksToPence r.liability
  let ras := sumBy o.results fun r => ticksToPence r.rasRelief
  Json.mkObj [
    ("id", Json.str h.id), ("country", Json.str "UK"), ("currency", Json.str "GBP"),
    ("incomeTax", money o.incomeTax),
    ("surtaxes", if o.cgt = 0 then Json.mkObj [] else Json.mkObj [("capitalGainsTax", money o.cgt)]),
    ("localIncomeTax", money 0),
    ("employeeSocial", money o.employeeSocial),
    ("benefits", money o.benefits),
    ("detail", Json.mkObj [
      ("taxYear", Json.str (paramsFor h.year).taxYear),
      ("rules", Json.str (if h.scottish then "Scottish taxpayer (Scottish rates on non-savings income)"
                          else "England, Wales and Northern Ireland")),
      ("incomeTaxIs", Json.str "ITA 2007 s. 23 liability (without the HICBC) less basic-rate relief at source on pension contributions"),
      ("liabilityITA2007s23", money liab), ("reliefAtSource", money ras),
      ("childBenefit", money o.childBenefit), ("hicbc", money o.hicbc),
      ("hicbcIn", Json.str (if h.cbStated ≥ 0 then "1100 (High Income Child Benefit Charge, ITEPA 2003 s. 681B)" else "benefits")),
      ("hicbcPayer", match o.hicbcPayer with | some i => Json.num (JsonNumber.fromInt ((i : Int) + 1)) | none => Json.null),
      ("capitalGainsTaxIn", Json.str "surtaxes.capitalGainsTax (TCGA 1992, a separate tax)"),
      ("employeeSocialIs", Json.str "Class 1 primary (annual earnings period) + Class 4; Class 2 nil (treated as paid above the small profits threshold)"),
      ("election", Json.str o.election),
      ("persons", Json.arr ((o.persons.zip o.results).map fun (x, r) => personJson x r).toArray)]),
    ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]

partial def loop (rd : Reading) (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let s := line.trimAscii.toString
  if s.isEmpty then loop rd h o else
  match Json.parse s with
  | .ok j =>
    let hh := parseHousehold j
    o.putStrLn (outputJson hh (householdCalc (paramsFor hh.year) rd hh)).compress
  | .error e => o.putStrLn (Json.mkObj [("error", Json.str e), ("input", Json.str s)]).compress
  loop rd h o

def legacyMain (args : List String) : IO Unit := do
  let base := if args.contains "--oecd" then Reading.oecd
              else if args.contains "--literal" then Reading.literal
              else if args.contains "--pe" then Reading.pe else Reading.hmrc
  -- single conventions, for attributing differences: --pe-ras --pe-ma --pe-ga --pe-cgt --pe-mca
  let rd := { base with
    peRasDeduction := base.peRasDeduction || args.contains "--pe-ras"
    peMaUnused := base.peMaUnused || args.contains "--pe-ma"
    peNoGiftAidCharge := base.peNoGiftAidCharge || args.contains "--pe-ga"
    peNoMca := base.peNoMca || args.contains "--pe-mca"
    psaLiteral := base.psaLiteral || args.contains "--psa-literal"
    ras := if args.contains "--ras-literal" then .mainRatesOnly
           else if args.contains "--ras-unconditional" || args.contains "--pe-cgt" then .unconditional
           else base.ras }
  let files := args.filter fun a => !a.startsWith "--"
  match files with
  | [f] =>
    let h ← IO.FS.Handle.mk f .read
    loop rd (IO.FS.Stream.ofHandle h) (← IO.getStdout)
  | _ => loop rd (← IO.getStdin) (← IO.getStdout)

end UkTax26R
