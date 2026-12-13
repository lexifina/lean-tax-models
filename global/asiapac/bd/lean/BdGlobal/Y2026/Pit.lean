import BdTax.Legacy

/-! # Bangladesh, key 2026 = income year 2026-27 (1 July 2026 - 30 June 2027)

The 2025 model is income year 2025-26 (`BdTax.country`, FA 2026 Schedule 2 Part 1 para (ক)); key 2026 is the next
fiscal year, the one in force on 2026-11-22 (PLAN.md fiscal-year rule). Para (ক) covers "২০২৬-২০২৭ এবং ২০২৭-২০২৮
করবর্ষ" (research bd.json pit, A), so the rates, exempt limits and minimum tax are the 2025 model's. The one change
(Finance Act 2026, Act No. 96 of 2026, s. 61, in force 1 July 2026): ITA 2023 s. 78 investment rebate = the least of
3 % of income, 10 % (was 15 %) of eligible investment and Tk 7.50 lakh (was 10 lakh). The Part 2 surcharge is
unchanged (FO 2025 per the 1.x note). Builder 3. -/

namespace BdGlobal.Y2026.Pit
open TaxKernel BdTax

def rebate26 (incomeK investmentKh : Int) : Int :=
  min (min (divR .halfUp (300 * pos incomeK) BP) (divR .halfUp (1000 * pos investmentKh) BP)) 750000

/-- ITA2023 SeventhSchedule2(a), replaced by FA2026s158(b) from1July2026:
"স্বাভাবিক ব্যক্তি কর্তৃক অর্জিত লভ্যাংশের উপর ১৫% (পনেরো শতাংশ)".
The national natural-person dividend rate is separate from regular income.
Official Bengali consolidation27August2026, PDFpp55-56; held
global/xbtest/raw/xr1/sources/bd_schedule2026_410.body.gz, raw SHA256
76e80c2dc0b0eb08938a464df97eb3eed7ddbfde011dd53b465a7c8277f3f95a.
Original URL and current/previous-year provision: ownbd/SOURCE_DIVIDEND_20261128.md.
FA2026s160(1)-(2) applies the annual rate from AY2026-27, so both income-year keys use15%.
Section78 excludes income subject to reduced rates from its income-based rebate. -/
def person26 (c : HouseholdLine) (i : Nat) (a : Adult) (other investment dividend : Int) : PersonOut :=
  let female := (c.str? (if i = 0 then "bdSex1" else "bdSex2")) == some "female"
  let flagB (k : String) := (c.bool? k).getD false
  let lim := exemptLimit a.age female (flagB (if i = 0 then "bdDisabled1" else "bdDisabled2"))
    (flagB (if i = 0 then "bdWarrior1" else "bdWarrior2"))
    (if i = 0 then ((c.int? "bdDisabledChildren").getD 0).toNat else 0)
  let sal := a.wages + taxablePension c i a
  let regularUnits := regularIncomeUnits c i sal a.selfEmployment other
  let regularTi := divR .halfUp regularUnits 1200 -- display only; no intermediate tax-base rounding.
  let dividend := pos dividend
  let listedGain := taxableListedGain c i -- SeventhSchedule1(b), SixthScheduleI(36).
  let tiUnits := regularUnits + 1200 * (dividend + listedGain)
  let ti := divR .halfUp tiUnits 1200
  let taxTicks := ((schedFor lim).mapLo (fun x => 1200 * x)).ticks regularUnits +
    1200 * 1500 * (dividend + listedGain) -- SeventhSchedule1(b)/2(a): ১৫% each.
  let deductionTicks := min taxTicks (rebateTicks regularUnits investment 1000 750000)
  let afterRebTicks := taxTicks - deductionTicks
  let dueTicks := if tiUnits > 1200 * lim then
    max afterRebTicks (1200 * BP * minTax (flagB "bdNewTaxpayer")) else afterRebTicks
  let t := divR .halfUp taxTicks (1200 * BP)
  let reb := divR .halfUp deductionTicks (1200 * BP)
  let tax := divR .halfUp dueTicks (1200 * BP) -- ITA331: round final amount payable.
  let nw := if i = 0 then (c.int? "bdNetWealth").getD 0 else (c.int? "bdNetWealth2").getD 0
  let cars := surchargeCars c i
  let sur := divR .halfUp (surchargeRate nw cars (surchargeBigHouse c i) * t) BP
  { ti, taxRates := t, reb, tax, surcharge := sur, limit := lim }

def compute26 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person26 c i a (share (c.interest + annualRentalIncome c + pos c.capitalGains -
      sumInts (classifiedListedGains c)) i)
      (if i = 0 then c.pensionContributions + max 0 c.charitable else 0) /- 2 Dec 2026: ITA 2023 s. 78 with Sixth Schedule Part 3: donations to the listed funds and institutions are eligible amounts of the rebate, like the investments -/ (share c.dividends i)
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "BD" "BDT" (s (·.tax))
    (surtaxes := [("netWealthSurcharge", s (·.surcharge))])
    (detail := [Out.d "taxableIncome" (s (·.ti)), Out.d "taxBeforeRebate" (s (·.taxRates)), Out.d "rebate78" (s (·.reb)),
      Out.dStr "exemptLimit" (String.intercalate "," (rs.map fun r => toString r.limit))])
    (unsupported := ["interest, rent and unclassified gains use regular rates; natural-person dividends and reconciled ordinary resident listed-company share gains use SeventhSchedule2(a)/1(b)15%, with SixthScheduleI(36) qualifying annual gains up to50lakh excluded; other capital-gain treatment and rental-income adjustments and source-tax refunds or final liability under FA2026 s. 91 / ITA s. 163 are not modelled",
      "owned full-year bdResidentialLettings use the ordinary s38(1)(e) allowance when fullyLet and allowanceFullySpent are absent; fullyLet=false or allowanceFullySpent=false requires partial-property or unspent-claim amounts and remains unsupported at gross",
      "rentalIncome defaults to net; bdRentalIncomeBasis=grossOwnedResidentialFullYear states owned ordinary full-year noncommercial gross rent with no unspent claim and applies s38(1)(e)25%; one or two adults use the existing scalar allocation convention; explicit ownership amounts use recipient records",
      "ITA331 rounds final annual tax payable; employment and numeric gross-rental allowance fractions are retained through the calculation; displayed components are rounded separately",
      "pensionContributions read as the eligible investment 'খ' of s. 78 (Sixth Schedule Part 3 limits not applied)",
      "no statutory employee social contribution modelled (none located; not searched further)",
      "environmental surcharge is separate from PIT: global vehicle assets support annual assessment; registration/fitness collections and prior-year arrears not modelled"] ++ surchargeFactsUnsupported c ++ pensionFactsUnsupported c ++ lossFactsUnsupported c)

def k26 : Country :=
  { BdTax.country with
    year := "2026-27"
    compute := compute26
    computeWith := fun _ c => compute26 c }

def evidence : String :=
  "income year 2026-27 (key 2026): FA 2026 Schedule 2 Part 1 para (ক) (tax years 2026-27 and 2027-28) as in the 2025 model; ITA 2023 s. 78 rebate as amended by FA 2026 s. 61 from 1 July 2026 (10 % of investment, cap Tk 7.50 lakh); Y2026/Pit.lean (builder 3)"

/- Guards. Income 3 000 000 and investment 2 000 000: 2025-26 rebate min (90 000, 300 000, 1 000 000) = 90 000 in both
years (3 % binds). Investment 500 000: 2025-26 15 % = 75 000, 2026-27 10 % = 50 000. Income 40 000 000 and investment
10 000 000: 2025-26 min (1 200 000, 1 500 000, 1 000 000) = 1 000 000; 2026-27 min (1 200 000, 1 000 000, 750 000) =
750 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rebate 3000000 2000000 = 90000 ∧ rebate26 3000000 2000000 = 90000
#guard rebate 3000000 500000 = 75000 ∧ rebate26 3000000 500000 = 50000
#guard rebate 40000000 10000000 = 1000000 ∧ rebate26 40000000 10000000 = 750000
def h1 : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 3000000 }], pensionContributions := 500000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax = (BdTax.country.computeWith [] h1).incomeTax + 25000
def h0 : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 3000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h0).incomeTax = (BdTax.country.computeWith [] h0).incomeTax

end BdGlobal.Y2026.Pit

-- B6 statute tests: begin (taka, income year 2026-27; expected values by arithmetic from the anchored rate (BdGlobal/Anchors.lean); not the model's output)
/- ITA 2023 Seventh Schedule para 2 (ক) as substituted by Finance Act 2026 s. 158 (খ): dividends of a natural person 15 %.
   One adult with only dividends: 1 000 000 -> 150 000; 2 000 000 -> 300 000 before the s. 78 rebate. -/
-- provenance: statute (ITA 2023 Seventh Schedule para 2 (ক) (FA 2026 s. 158), via anchor anchor_BdGlobal_Y2026_Pit_person26)
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40 }], dividends := 1000000 }).detail.lookup "taxBeforeRebate" == some (Lean.toJson (150000 : Int))
#guard (BdGlobal.Y2026.Pit.compute26 { id := "a", year := 2026, adults := [{ age := 40 }], dividends := 2000000 }).detail.lookup "taxBeforeRebate" == some (Lean.toJson (300000 : Int))
-- B6 statute tests: end
