import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Palestine (Palestinian Authority, West Bank): income tax of resident individuals, 2025

Access tier A for the tax (decree-law and every amendment the official gazette's catalogue lists, as published by
Al-Muqtafi, the Birzeit University legal database that Global law's catalogue cites as its source); contributions not
modelled. Gaza has been administered separately since 2007; this is the PA law.
Sources (Internet Archive copies of muqtafi.birzeit.edu/pg/getleg.asp?id=…, which does not answer directly;
`ps/law/rescue/`, sha256 in SHA256SUMS):
* Decree-Law No. 8 of 2011 on Income Tax (Al-Waqa'i' special issue 5, 2011-10-24; muqtafi id 16266, capture
  2025-01-06): art. 12(1) exemptions of a resident natural person (a) annual exemption, (b)-(c) transport allowance,
  (d) employee contributions to pension/savings/health/social-security funds, (e) housing, (f) university;
  art. 14(1) "يعتبر كل من الزوج والزوجة مكلفاً مستقلاً" (spouses taxed separately), 14(2) each spouse has the
  exemptions except (e) and (f), 14(3) optional joint assessment; art. 16(1) rates on a natural person's taxable income.
* Decree-Law No. 4 of 2014 (issue 106, 2014-04-10; id 16576): art. 16(5) replaced: "تستوفى الضريبة بنسبة (%10) على
  الأرباح ... على أن تقتطع من المصدر" (10 % on dividends, withheld at source); art. 31(8) (5 % final tax on bank
  interest) repealed.
* Decree-Law No. 5 of 2015 (issue 112, 2015-04-29; id 16702): art. 12(1)(a) "إعفاء سنوي مقداره (36.000) شيكل";
  art. 16(1): "من (1) حتى (75.000) شيكل بنسبة (5 %) ... من (75.001) حتى (150000) شيكل بنسبة (10 %) ... ما زاد عن ذلك
  بنسبة (15 %)".
* Decree-Law No. 14 of 2016 (issue 123, 2016-07-31; id 16814): agricultural income exempt (art. 7(20)).
Global law's catalogue of the Waqa'i' (complete to 2026-10-29) lists no later text whose title mentions income tax.
Household mapping: each adult is a separate taxpayer (art. 14(1)); taxable income = wages + self-employment + rent
(net, art. 3 sources) less the 36,000-shekel exemption; dividends 10 % at source (art. 16(5)); transport allowances
and fund contributions (art. 12(1)(b)-(d)) are not in the household contract. Rounding: whole shekels, down.
-/

namespace PsTax
open TaxKernel

/-- art. 16(1) as replaced by Decree-Law 5/2015. -/
def sched : Schedule := Schedule.ofList [(0, 500), (75000, 1000), (150000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- art. 12(1)(a) as replaced by Decree-Law 5/2015. -/
def exemption : Int := 36000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 75000 = 3750 ∧ sched.tax Rule.unitDown 150000 = 11250

def personTax (income : Int) : Int × Int :=
  let ti := pos (income - exemption)
  (sched.tax Rule.unitDown ti, ti)

/-- ITL 8/2011 arts. 1, 12(1), 31: resident allowance is not a nonresident assessment.
    Official WAFA 30354 SHA256 d1adb1879aba85401ffba44cc34c5661a8ac266b7857674d1a15388afe603480;
    current-year/source/withholding limits: owners/PS/NONRESIDENT_SCOPE_REVIEW.md. -/
def adultFalseField (c : HouseholdLine) (i : Nat) (key : String) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr adults) =>
    match (adults.toList.getD i Lean.Json.null).getObjVal? key with
    | .ok (.bool false) => true
    | _ => false
  | _ => false

/-- Existing adult residence aliases share the excluded class; no alternative tariff.
    Source/contract: owners/PS/ADULT_TAX_RESIDENT_REVIEW.md. -/
def explicitNonresident (c : HouseholdLine) (i : Nat) : Bool :=
  adultFalseField c i "resident" || adultFalseField c i "taxResident"

/-- Assigned net rent stays with its recorded taxpayer (ITL 8/2011 arts. 3, 6, 14).
    The list is computed by the native global route; the legacy entry uses [].
    Sources/current-year limits: owners/PS/RENT_OWNERSHIP_REVIEW.md. -/
def outWithRentAllocation (c : HouseholdLine) (assigned : List Int) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rent (i : Nat) : Int := share (c.rentalIncome - sumInts assigned) i + assigned.getD i 0
  let incomes := (List.range c.adults.length).zip c.adults |>.map fun (i, a) => a.wages + a.selfEmployment + rent i
  -- 2026-11-30: ITL DL 8/2011 art. 3 ("كافة الدخول المتحققة لأي شخص من أي مصدر خاضعة للضريبة") and art. 31(2): a
  -- resident paying "أي مبلغ خاضع للضريبة" to a non-resident withholds "(10%) من المبلغ كضريبة مقطوعة ونهائية" (the 2014,
  -- 2015 and 2016 amending decree-laws held touch only art. 31(8)). Key 2026: a non-resident's wages and rent (domestic, from
  -- a resident payer) bear 10 % final; no art. 12(1) allowance (resident only). Self-employment stays unpriced.
  let res := incomes.zipIdx.map fun (income, i) =>
    if explicitNonresident c i then
      (if c.year == 2026 then
        let base := pos ((c.adults.getD i default).wages) + pos (rent i)
        (divR .down (1000 * base) BP, base)
      else (0, 0))
    else personTax income
  let nonresidentNotes := (List.range c.adults.length).zip c.adults |>.filterMap fun (i, a) =>
    if explicitNonresident c i && (a.wages != 0 || a.selfEmployment != 0 || rent i != 0) then
      let key := if adultFalseField c i "resident" then "resident" else "taxResident"
      some s!"Adult {i + 1}: {key}=false excludes the resident individual calculation; nonresident wage, self-employment and allocated rent assessment is not modelled. Resident-payer/source/withholding facts and current-year rules have not been established (ITL arts. 1, 12(1), 31); zero computed resident component is not a finding of zero nonresident liability"
    else none
  let divTax := divR .down (1000 * pos c.dividends) BP
  Out.make c "PS" "ILS" (sumInts (res.map (·.1))) (surtaxes := [("dividendTaxAtSource", divTax)])
    (employeeSocial := 0)
    (detail := [Out.d "taxableIncome" (sumInts (res.map (·.2))),
      Out.dStr "note" "Decree-Law 8/2011 as amended by 4/2014, 5/2015, 14/2016: exemption 36,000 ILS, 5/10/15 % at 75,000/150,000; spouses separate (art. 14); dividends 10 % at source"])
    (unsupported := ["employee contributions to pension, health or social-security funds (exempt under art. 12(1)(d)) not modelled: employeeSocial = 0"] ++
      (if c.interest ≠ 0 then ["interest: the 5 % final tax on bank interest (art. 31(8)) was repealed in 2014; its current treatment was not established"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains (art. 7(16) exempts gains on securities from investment portfolios) not modelled"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions (art. 7 exemptions) not modelled"] else []) ++
      (if c.isCouple then ["optional joint assessment of spouses (art. 14(3)) not modelled"] else []) ++ nonresidentNotes)

def out (c : HouseholdLine) : Out := outWithRentAllocation c []

def country : Country := { code := "PS", name := "Palestine (PA, West Bank)", currency := "ILS", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

end PsTax

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ps_maqam_itl_dl8_2011_141.txt: "أصلي، لتصبح على النحو الآتي: “ أ. إعفاء سنوي مقداره (36.000) شيكل ”. المادة (4) تعديل الفقرة (1) من المادة (16) تعدل الفقرة (1) من المادة (16) من القانون الأصلي، لتصبح على النحو الآتي: “ 1. تـُسـتـوفى الضريبة على الدخل الخاضع لأي شخص طبيعي حسب النسب والشرائح الآتية: ‌أ. من (1) حتى (75.000) شيكل بنسبة (5 %). ‌ب. من (75.001) حتى (150000) شيكل بنسبة (10 %). ‌ج. ما زاد عن ذلك بنسبة (15 %)”.", quoted; bands as printed: from 0: 5 %; from 75,000: 10 %; from 150,000: 15 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PsTax.sched.ticks 74999 == 37499500
#guard PsTax.sched.ticks 75000 == 37500000
#guard PsTax.sched.ticks 75001 == 37501000
#guard PsTax.sched.ticks 149999 == 112499000
#guard PsTax.sched.ticks 150000 == 112500000
#guard PsTax.sched.ticks 150001 == 112501500
#guard PsTax.sched.ticks 165000 == 135000000
-- B3 band statute tests: end

-- O3b literal pins: begin
-- provenance: statute (law/ps_maqam_itl_dl8_2011_141.txt, DL 5/2015 replacing art. 12(1)(a): "إعفاء سنوي مقداره (36.000) شيكل"; art. 16(1) 5 % to 75,000 then 10 %): income 136,000 -> taxable 100,000 -> 5 % x 75,000 + 10 % x 25,000 = 3,750 + 2,500 = 6,250
#guard PsTax.personTax 136000 == (6250, 100000)
-- provenance: statute (law/ps_maqam_itl_dl8_2011_139.txt, art. 31(2): "خصم بنسبة (10%) من المبلغ كضريبة مقطوعة ونهائية"): non-resident adult, 2026, wages 123,450 -> 10 % = 12,345, no allowance
#guard (PsTax.out { id := "o3b", year := 2026, adults := [{ wages := 123450 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])] }).incomeTax == 12345
-- provenance: statute (DL 8/2011 art. 16(5) as replaced by DL 4/2014 art. 3, law/ps_maqam_itl_dl8_2011_140.txt: dividends 10 % at source): dividends 123,450 -> 12,345
#guard (PsTax.out { id := "o3b", dividends := 123450 }).surtaxes.lookup "dividendTaxAtSource" == some 12345
-- O3b literal pins: end
