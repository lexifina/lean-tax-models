import CnhkGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Hong Kong 2025/26: rates, government rent, ad valorem stamp duty (4100, 4400)
(B: tables of the Rating and Valuation Department and IRD.) Rating Ordinance (Cap. 116) s. 19: 5 % for non-domestic tenements; from 1 January 2025 domestic tenements use 5 % on the first
HKD 550,000, 8 % on the next HKD 250,000 and 12 % on the remainder (official RVD schedule: https://www.rvd.gov.hk/en/progressive_rating_system.html).
The model treats `home` as domestic; ambiguous realEstate / land kinds retain 5 %. The 2025/26 first-quarter rate concession and 2026/27
first-two-quarter concessions follow the official RVD calculator; the 2025/26 ceiling is HKD 500 per property (Budget Support Measures: https://www.budget.gov.hk/2025/eng/budget46.html).
Government Rent (Cap. 515) 3 % of rateable value; both use the annual value (`annualValue`). Stamp Duty Ordinance s. 18A: any fraction of $1 in the duty is reckoned as $1;
IRO official historical rate table https://www.ird.gov.hk/eng/pdf/sd_pty_rates.pdf,
Last-Modified 29 May 2026, note (iii): "where the stamp duty calculated includes a
fraction of $1, round-up the duty to the nearest $1" (effective from 1 July 1998;
unchanged for both 2025 and 2026). Stamp Duty Ordinance Sch. 1 head 1 (1AAB) Scale 2 (from 2024-02-28
for all buyers; 2025-02-26: $100 up to $4 m): `avd`, with the marginal relief bands.
Session 11 (year in force): IRD "AVD" FAQ (Internet Archive 2025-01-06 and 2025-06-30, `cn-hk/law/hk_ird_avd_faq_wb*.html`):
Scale 2 for instruments executed from 22 February 2023 and before 26 February 2025: up to $3,000,000 $100; to $3,528,240
$100 + 10 % of the excess over $3,000,000; to $4,500,000 1.50 %; above, as from 26 February 2025 (`avd24`). The rate is taken
by the purchase record's `"date"`; an undated purchase whose duty differs between the two scales ($3,000,001-$4,323,779) is
not booked and is listed (grade C).
-/

namespace CnhkGlobal.Property
open TaxKernel TaxKernel.Global

def domesticRates : Schedule := Schedule.ofUpper [(550000, 500), (800000, 800)] 1200

-- provenance: property (well-formedness of the parameter record)
theorem domesticRates_valid : TaxKernel.Schedule.wf domesticRates = true := by decide

def prop0 : PropertyTax :=
  { name := "Rates", sched := Schedule.flat 500, homeSched := some domesticRates, onAnnualValue := true, ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def prop1 : PropertyTax :=
  { name := "Government rent (3 %)", sched := Schedule.flat 300, onAnnualValue := true, ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem prop1_valid : TaxKernel.Global.PropertyTax.wf prop1 = true := by decide

def ratesReliefQuarters (year : Nat) : Nat :=
  if year == 2025 then 1 else if year == 2026 then 2 else 0

/-- RVD rounds each quarterly rates component to the nearest HKD before summing the year. -/
def ratesQuarterAmount (rateBp value : Int) : Int :=
  divR .halfUp (rateBp * pos value) (BP * 4)

def ratesQuarterGross (year : Nat) (a : Asset) : Int :=
  let v := pos (prop0.value a)
  if a.kind == .home then
    if year >= 2025 then
      ratesQuarterAmount 500 (min v 550000)
        + ratesQuarterAmount 800 (min (pos (v - 550000)) 250000)
        + ratesQuarterAmount 1200 (pos (v - 800000))
    else ratesQuarterAmount 500 v
  else ratesQuarterAmount 500 v

def ratesAnnualGross (year : Nat) (a : Asset) : Int :=
  (List.range 4).foldl (fun total _ => total + ratesQuarterGross year a) 0

/-- Each concession installment is capped at that quarter's rates payable, as in the RVD calculator. -/
def ratesAnnualCredit (year : Nat) (a : Asset) : Int :=
  (List.range 4).foldl (fun total quarter =>
    total + (if quarter < ratesReliefQuarters year then min (ratesQuarterGross year a) 500 else 0)) 0

def ratesCharges (year : Nat) (as : List Asset) : List Charge :=
  (as.zipIdx.filter fun (a, _) => prop0.kinds.contains a.kind).map fun (a, i) =>
    charge .propertyRecurrent prop0.name (prop0.value a) id (fun _ => ratesAnnualGross year a)
      (ratesAnnualCredit year a) (event := s!"asset {i + 1}") (level := .local)
      (statute := "Rating Ordinance (Cap. 116) s. 19; RVD progressive scale: https://www.rvd.gov.hk/en/progressive_rating_system.html; rates concession: https://www.budget.gov.hk/2025/eng/budget46.html; year-specific quarters: https://www.rvd.gov.hk/js/calculator.js")

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      ratesCharges g.year g.assets
      ++ prop1.charges g.assets "Government Rent (Assessment and Collection) Ordinance Cap. 515 s. 8" (level := .local) }

/-- Ad valorem stamp duty, Scale 2 (whole-amount rates with marginal relief), from 2025-02-26. -/
def avd (p : Int) : Int :=
  if p ≤ 4000000 then 100 else if p ≤ 4323780 then 100 + divR .up (p - 4000000) 5
  else if p ≤ 4500000 then divR .up (150 * p) BP else if p ≤ 4935480 then 67500 + divR .up (p - 4500000) 10
  else if p ≤ 6000000 then divR .up (225 * p) BP else if p ≤ 6642860 then 135000 + divR .up (p - 6000000) 10
  else if p ≤ 9000000 then divR .up (300 * p) BP else if p ≤ 10080000 then 270000 + divR .up (p - 9000000) 10
  else if p ≤ 20000000 then divR .up (375 * p) BP else if p ≤ 21739120 then 750000 + divR .up (p - 20000000) 10
  else divR .up (425 * p) BP
def avdF : Family :=
  { name := "4400 ad valorem stamp duty", covers := [.transactions],
    run := fun _ g _ => (g.purchases.filter (·.kind.isRealEstate)).zipIdx.map fun (p, i) =>
      charge .transactions "Ad valorem stamp duty (Scale 2)" (max p.price p.assessed) id avd (event := s!"purchase {i + 1}") (statute := "SDO Cap. 117 Sch. 1 head 1 (1AAB) Scale 2") }

/-- Scale 2 for instruments executed before 26 February 2025 (from 22 February 2023): IRD AVD FAQ, captures 2025-01-06 and
2025-06-30. Above $4,500,000 the two scales are the same. -/
def avd24 (p : Int) : Int :=
  if p ≤ 3000000 then 100 else if p ≤ 3528240 then 100 + divR .up (p - 3000000) 10
  else if p ≤ 4500000 then divR .up (150 * p) BP else avd p
/-- The date of purchase `i` (`"date"` on the input record), as yyyymmdd. -/
def purDay (g : CanonGlobal) (i : Nat) : Option Nat :=
  AdvanceTax.dayOfRecord ((TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null)
/-- An undated purchase is booked only where both scales give the same duty. -/
def avdOn (day : Option Nat) (p : Int) : Option Int :=
  match day with
  | some d => some (if d < 20250226 then avd24 p else avd p)
  | none => if avd24 p == avd p then some (avd p) else none
def avdDF : Family :=
  { name := "4400 ad valorem stamp duty", covers := [.transactions],
    run := fun _ g _ => (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).filterMap fun (p, i) =>
      let v := max p.price p.assessed
      (avdOn (purDay g i) v).map fun d =>
        charge .transactions (if (purDay g i).any (· < 20250226) then "Ad valorem stamp duty (Scale 2, instruments before 26 February 2025)" else "Ad valorem stamp duty (Scale 2)")
          v id (fun _ => d) (event := s!"purchase {i + 1}") (statute := "SDO Cap. 117 Sch. 1 head 1 (1AAB) Scale 2 (as from 22 February 2023 / as from 26 February 2025)") }

def families : List Family := [fam0, avdDF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.zipIdx.any (fun (p, i) => p.kind.isRealEstate && (avdOn (purDay g i) (max p.price p.assessed)).isNone) then ["ad valorem stamp duty: an undated purchase between $3,000,001 and $4,323,779 (Scale 2 changed on 26 February 2025): not booked (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .home, value := 9000000, annualValue := 200000 } == 10000
#guard ratesAnnualGross 2025 { kind := .home, value := 100000, annualValue := 100000 } == 5000
#guard ratesAnnualCredit 2025 { kind := .home, value := 100000, annualValue := 100000 } == 500
#guard ratesAnnualGross 2025 { kind := .home, value := 800000, annualValue := 800000 } == 47500
#guard ratesAnnualGross 2025 { kind := .home, value := 9000000, annualValue := 9000000 } == 1031500
#guard ratesAnnualCredit 2026 { kind := .home, value := 100000, annualValue := 100000 } == 1000
#guard ratesAnnualGross 2025 { kind := .realEstate, value := 900000, annualValue := 900000 } == 45000
#guard avd 3000000 == 100
#guard avd 5000000 == 112500
#guard avd24 3500000 == 50100
#guard avd 3500000 == 100
#guard avd24 4000000 == 60000
#guard avd24 6000000 == avd 6000000
#guard avdOn none 3500000 == none
#guard avdOn none 5000000 == some 112500
#guard avdOn (some 20250225) 3500000 == some 50100
#guard avdOn (some 20250226) 3500000 == some 100

-- O3C literal pins: begin
-- provenance: statute (Cap. 117 Sch. 1 head 1 Scale 2 (a)-(k), law/hk_cap-117_sch-1_gl_20261213.md, in force from 26.2.2025 and through 2026; IRD AVD FAQ capture 6.1.2025 for the scale before 26.2.2025 ($3,000,001 to $3,528,240: $100 + 10 % of the excess over $3,000,000); RVD progressive rating page: first $550,000 5 %, next $250,000 8 %, remainder 12 %, Rating (Amendment) Ordinance 2024, from 1.1.2025; expected values by hand)
-- avd: 4,000,001 -> 100 + up(1/5) = 101; 4,500,001 -> 67,500 + up(0.1) = 67,501; 6,000,001 -> 135,001; 6,642,861 -> up(3 % = 199,285.83) = 199,286
-- 9,000,001 -> 270,001; 20,000,001 -> 750,001. Band ends (b),(c),(e),(g),(i),(j) upper cut-offs meet the next band (marginal relief): a one-dollar shift there gives the same duty.
#guard avd 4000001 == 101
#guard avd 4500001 == 67501
#guard avd 6000001 == 135001
#guard avd 6642861 == 199286
#guard avd 9000001 == 270001
#guard avd 20000001 == 750001
-- avd24: 3,000,001 -> 101; 3,528,241 -> up(1.5 % = 52,923.6) = 52,924
#guard avd24 3000001 == 101
#guard avd24 3528241 == 52924
-- rates (home, 2025 and later), per quarter rounded half up: 550,025: 6,875 + round(8 % x 25 / 4 = 0.5) = 6,876, a year 27,504
-- 800,017: 6,875 + 5,000 + round(12 % x 17 / 4 = 0.51) = 11,876, a year 47,504
#guard ratesAnnualGross 2025 { kind := .home, value := 550025, annualValue := 550025 } == 27504
#guard ratesAnnualGross 2026 { kind := .home, value := 800017, annualValue := 800017 } == 47504
-- O3C literal pins: end

end CnhkGlobal.Property
