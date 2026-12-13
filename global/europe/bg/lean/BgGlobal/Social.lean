import BgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# BG 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/BgTax/Params.lean`, vendored, sha256 in VENDORED.sha256).
* BgTax.Params `erTotal`: "pension 7.1 + 2 × 0.56 = 8.22 % (КСО чл. 6, ал. 3, т. 9, б. \"б\"), GIM 2.1 %, unemployment 0.6 %, universal fund 2.8 %, work accident 0.4 % ..., health 4.8 % ... → 18.92 %"
* `maxInsurable`: ЗБДОО 2025 чл. 9 "максимален месечен размер на осигурителния доход - 3 750 лв." (Jan-Mar), "4 130 лв." (Apr-Dec): annual 3 × 3 750 + 9 × 4 130 = 48 420
-/

namespace BgGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Осигурителни вноски (работодател)", sched := Schedule.flat 1892, ceiling := 48420 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

-- ЗБДОО 2025 чл. 9, т. 2, б. „в“: „максимален месечен размер на осигурителния доход – 4 130 лв.“;
-- чл. 14, т. 2, прил. № 2А: „10 Производство на хранителни продукти 0,7“.
def c0June : Contribution := { c0 with sched := Schedule.flat 1922, ceiling := 12 * 4130 }

-- provenance: property (well-formedness of the parameter record)
theorem c0June_valid : TaxKernel.Contribution.wf c0June = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "КСО чл. 6, ал. 3; ЗБДОО 2025 чл. 9, 14: 18,92 % assuming the 0,4 % work-accident group; ceiling 48 420 лв. (3 × 3 750 + 9 × 4 130)")]

def useJuneSnapshot (args : List String) (g : CanonGlobal) : Bool :=
  g.year == 2025 && args.contains "--euromod" && !args.contains "--statutory-social"

def contribsJune : List (Contribution × Oecd × String) :=
  [(c0June, .sscEmployer, "ЗБДОО 2025 чл. 9, т. 2, б. в; чл. 14, т. 2, прил. № 2А: EUROMOD household comparison, 30 June annualized; assumes the 0,7 % activity group (not a general statutory rate)")]

def riskInput (g : CanonGlobal) (index : Nat) : Option Lean.Json := do
  guard (g.year == 2025 || g.year == 2026)
  let adult ← (TaxKernel.K.«adults».arr g.household.raw)[index]?
  (adult.getObjVal? TaxKernel.K.«bgWorkAccidentBp».name).toOption

def activityInput (g : CanonGlobal) (index : Nat) : Option Lean.Json := do
  guard (g.year == 2025 || g.year == 2026)
  let adult ← (TaxKernel.K.«adults».arr g.household.raw)[index]?
  (adult.getObjVal? TaxKernel.K.«bgEconomicActivityCode».name).toOption

/-- ЗБДОО 2026 чл. 14, прил. № 2 (1.1-31.7) и 2А (1.8-31.12), код 62 „Дейности в областта на информационните технологии“: „0,4“ / „0.4“ на сто (bp). -/
def tzpbIt26 : Int := 40
/-- ЗБДОО 2026 чл. 14, прил. № 2, код 71 „Архитектурни и инженерни дейности; технически изпитвания и анализи“: „0,7“ на сто до 31 юли (bp). -/
def tzpbArchJan26 : Int := 70
/-- ЗБДОО 2026 чл. 14, прил. № 2А, код 71: „0.5“ на сто от 1 август (bp). -/
def tzpbArchAug26 : Int := 50
/-- ЗБДОО 2026 чл. 14, прил. № 2 и 2А: the rates the tables use, „0,4“, „0,5“, „0,7“, „0,9“, „1,1“ на сто (bp). -/
def tzpbGroups26 : List Int := [40, 50, 70, 90, 110]

def activityTariff (year : Nat) (code : Lean.Json) : Option (String × (Nat → Int)) :=
  -- ЗБДОО 2025 и 2026 чл. 14, прил. № 2 и 2А: „62 Дейности в областта на информационните технологии“:
  -- 2025 „0,4“/„0,4“; 2026 „0,4“/„0.4“.
  if code == Lean.toJson (62 : Nat) || code == .str "62" then some ("62", fun _ => tzpbIt26)
  -- „71 Архитектурни и инженерни дейности; технически изпитвания и анализи“:
  -- 2025 „0,7“/„0,7“; 2026 „0,7“ до юли и „0.5“ от август.
  else if code == Lean.toJson (71 : Nat) || code == .str "71" then
    some ("71", fun month => if year == 2026 && month >= 7 then tzpbArchAug26 else tzpbArchJan26)
  else none

def declaredBp (raw : Lean.Json) : Option Int := do
  let rate ← raw.getInt?.toOption
  -- ЗБДОО 2025 и 2026, чл. 14, приложения № 2 и 2А: ТЗПБ „0,4“, „0,5“, „0,7“, „0,9“, „1,1“ на сто.
  guard (tzpbGroups26.contains rate)
  return rate

def monthlyEmployerCharge (index : Nat) (wages rate : Int) (insurable : Int → Int)
    (statute : String) : Charge :=
  -- ЗБДОО чл. 9, т. 1 и 2, б. „в“: „максимален месечен размер на осигурителния доход“.
  let cents := insurable (wages * 100)
  charge .sscEmployer c0.name wages (fun _ => cents / 100)
    (fun _ => c0.round.ofTicks (rate * cents / 100)) (event := s!"adult {index + 1}")
    (level := .social) (bearer := .employer) (statute := statute)

def declaredCharges (g : CanonGlobal) (index : Nat) (wages : Int) (insurable : Int → Int)
    (basis : String) : Option (List Charge) := do
  let raw ← riskInput g index
  let some risk := declaredBp raw | return []
  let rate := BgTax.erTotal - 40 + risk
  return [monthlyEmployerCharge index wages rate insurable
    s!"{basis}; ЗБДОО чл. 14, прил. № 2 и 2А: declared full-year ТЗПБ group {risk} bp, even monthly pay"]

def activityCharges (g : CanonGlobal) (index : Nat) (wages ordinaryRate : Int)
    (cap : Nat → Int) (basis : String) : Option (List Charge) := do
  let code ← activityInput g index
  if let some (division, riskAt) := activityTariff g.year code then
    if let some raw := riskInput g index then
      let some supplied := declaredBp raw | return []
      if !(List.range 12).all (fun month => riskAt month == supplied) then return []
    let amounts := (BgTax.monthlyParts (wages * 100)).foldl (fun (totals : Int × Int) (month, pay) =>
      let insured := min pay (cap month)
      (totals.1 + insured, totals.2 + insured * (ordinaryRate - 40 + riskAt month))) (0, 0)
    return [charge .sscEmployer c0.name wages (fun _ => amounts.1 / 100)
      (fun _ => c0.round.ofTicks (amounts.2 / 100)) (event := s!"adult {index + 1}")
      (level := .social) (bearer := .employer) (statute := basis ++ "; ЗБДОО чл. 14, прил. № 2 и 2А: КИД " ++ division)]
  else if (riskInput g index).isSome then none else return []

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let schedule := if useJuneSnapshot args g then contribsJune else contribs
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let june := args.contains "--euromod" && !args.contains "--statutory-social"
    let base := if june then BgTax.insurableYearJ g.year else BgTax.insurableYearY g.year
    let basis := if june then "ЗБДОО 2025 чл. 9: EUROMOD 30 June annualized" else
      "ЗБДОО 2025 чл. 9, т. 1 и 2, б. в: месечен максимум 3 750 лв. / 4 130 лв."
    let cap := if june then BgTax.maxInsurableJ g.year else BgTax.maxInsurableY g.year
    (activityCharges g i a.wages BgTax.erTotal cap basis).getD <|
    (declaredCharges g i a.wages base basis).getD <|
    if g.year == 2025 && !june then
      -- ЗБДОО 2025 чл. 9, т. 1 и 2, б. „в“: „3 750 лв.“ до 31 март; „4 130 лв.“ от 1 април (ДВ 25/2025, parliament.bg act 166102).
      let lowest := args.contains "--statutory-social"
      let rate := if lowest then BgTax.erTotal else BgTax.erTotal - 40 + 70
      [monthlyEmployerCharge i a.wages rate base
        (basis ++ "; ЗБДОО чл. 14, прил. № 2 и 2А: assumed ТЗПБ group " ++ (if lowest then "0,4 %" else "0,7 %") ++ ", even monthly pay")]
    else schedule.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges args g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["BG 2200/3000: ЗБДОО 2025 (via the 1.x model)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let employees := g.household.adults.zipIdx.filter fun (adult, _) => 0 < adult.wages
  (if g.entity != .company && employees.any (fun (_, index) => (riskInput g index).isNone && (activityInput g index).isNone) then
    if useJuneSnapshot args g then
      ["2200: EUROMOD 30 June household comparison assumes the 0,7 % work-accident group; use --statutory-social for the split-year ceiling and lowest-group rate"]
    else if g.year == 2025 && !args.contains "--statutory-social" then
      ["2200: assumes even monthly pay and the 0,7 % work-accident group; applies each month's ceiling separately (ЗБДОО 2025 чл. 9: 3 750 лв. до 31 март, 4 130 лв. от 1 април); --statutory-social: the lowest group"]
    else if g.year == 2025 || g.year == 2026 then
      ["2200: assumes even monthly pay and the lowest work-accident group; applies each month's ceiling separately"]
    else ["monthly ceilings taken as one annual ceiling (even monthly pay); work-accident rate of the lowest group"]
  else [])
  ++ (if g.entity != .company && employees.any (fun (_, index) =>
    ((riskInput g index).map fun raw => (declaredBp raw).isNone).getD false) then
    ["2200: invalid bgWorkAccidentBp; employer charge not computed for that employee (ЗБДОО чл. 14)"] else [])
  ++ (if g.entity != .company && employees.any (fun (_, index) =>
    (activityInput g index).any (fun code => (activityTariff g.year code).isNone) && (riskInput g index).isNone) then
    ["2200: economic activity not covered by the dated tariff table; no employer charge for that employee"] else [])
  ++ (if g.entity != .company && employees.any (fun (_, index) =>
    ((activityInput g index).bind (activityTariff g.year)).any (fun tariff =>
      ((riskInput g index).bind declaredBp).any (fun supplied => (List.range 12).any (fun month => tariff.2 month != supplied)))) then
    ["2200: declared full-year risk rate conflicts with the activity's dated rates; no employer charge for that employee"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 9161
#guard c0June.amount 50000 == 9525
#guard c0June.amount 200000 == 9525

end BgGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/zbdoo2025_art009_bglaw_75dd2a7977a6.md, ЗБДОО 2025 чл. 9: т. 1 (1 януари - 31 март) "в) максимален месечен размер на осигурителния доход - 3 750 лв." and т. 2 (1 април - 31 декември) "в) ... - 4 130 лв.": 3 x 3 750 + 9 x 4 130 = 48 420, quoted): ceiling 48,420; earnings above 48,420 add nothing, 48,419 counts less
#guard BgGlobal.Social.c0.ticks 48421 == BgGlobal.Social.c0.ticks 48420 && BgGlobal.Social.c0.ticks 96840 == BgGlobal.Social.c0.ticks 48420
#guard decide (BgGlobal.Social.c0.ticks 48419 < BgGlobal.Social.c0.ticks 48420)
-- provenance: statute (same text, т. 2 в): 4 130 лв. a month from 1 April 2025, the June snapshot annualised: 12 x 4 130 = 49 560, quoted): ceiling 49,560; earnings above 49,560 add nothing, 49,559 counts less
#guard BgGlobal.Social.c0June.ticks 49561 == BgGlobal.Social.c0June.ticks 49560 && BgGlobal.Social.c0June.ticks 99120 == BgGlobal.Social.c0June.ticks 49560
#guard decide (BgGlobal.Social.c0June.ticks 49559 < BgGlobal.Social.c0June.ticks 49560)
-- B4 contribution ceiling statute tests: end
