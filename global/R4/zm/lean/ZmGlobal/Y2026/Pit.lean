import ZmGlobal.Model
import TaxKernel.WellFormed

/-! # Zambia 2026: the PIT line with the 2026 NAPSA ceiling

The income-tax bands are unchanged for 2026 (the key's former `.same` evidence, kept in `evidence`). The employee NAPSA
share (5 %, the 1.x `ZmTax.napsa`, capped at the 2025 ceiling K34 164 a month) takes the 2026 ceiling K37 236 a month
(reviewer R5 zm 5, B: PaySpace, Sage, PwC agree on K1 861.80 a side; secondary). NAPSA is not deducted from the income-tax
base in the 1.x (official ZRA PAYE guidance: deduction ceased1January2018), so only `employeeSocial` and the `napsa` detail change. BuilderB6; hw1 preserves employee NHIMA from ZmTax.out when replacing NAPSA (Reg9/ThirdSchedule, official NHIMA registration guidance). -/

namespace ZmGlobal.Y2026.Pit
open TaxKernel

-- National Pension Scheme Act Cap. 256 & SI 22/2000; 2026 ceiling K37,236/mo (Gazette No. 7861 of 31 Dec 2025, SI Supp. p. 916): 5 % exact to ngwee (K1,861.80/mo = K22,341.60/yr), nearest whole Kwacha
def napsa26 : Contribution := { Contribution.flatCapped "NAPSA" 500 (37236 * 12) with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem napsa26_valid : TaxKernel.Contribution.wf napsa26 = true := by decide

/-- Rental income turnover tax (2026): Charging Schedule para 5 (e) as amended by Income Tax (Amendment) (No. 2) Act No. 17 of 2025
s. 17 (a) (in operation 1 Jan 2026; held `world/B09-southern-africa/zm/law/ita_amend_17_2025.pdf`, sha256
`e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`):
"(i) zero percent per annum on turnover that does not exceed thirty thousand Kwacha;
(ii) four percent per annum on turnover between thirty thousand Kwacha and eight hundred thousand Kwacha; or
(iii) sixteen percent per annum on turnover that exceeds eight hundred thousand Kwacha;". -/
def rentalSched26 : Schedule :=
  Schedule.ofList [(0, 0), (30000, 400), (800000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem rentalSched26_valid : TaxKernel.Schedule.wf rentalSched26 = true := by decide

def rentalTax26 (grossRent : Int) : Int := rentalSched26.tax Rule.unitDown (pos grossRent)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rentalTax26 30000 = 0 ∧ rentalTax26 800000 = 30800 ∧ rentalTax26 1000000 = 62800

def out26 (c : HouseholdLine) : Out :=
  let o := ZmTax.out c
  let w5 := (c.bool? "w5Contrib").getD true
  let np := if w5 then sumInts (c.adults.map fun a => napsa26.amount a.wages) else 0
  let rt25 := ZmTax.rentalTax25 c.rentalIncome
  let rt26 := rentalTax26 c.rentalIncome
  let it26 := o.incomeTax - rt25 + rt26
  let itBefore26 := it26 + ZmTax.totalDisabilityCredit c
  { o with
    incomeTax := it26
    employeeSocial := o.employeeSocial - (if w5 then sumInts (c.adults.map fun a => ZmTax.napsa.amount a.wages) else 0) + np
    detail := o.detail.map fun (k, v) =>
      if k == "napsa" then (k, Lean.toJson np)
      else if k == "taxBeforeCredits" then (k, Lean.toJson itBefore26)
      else if k == "rentalIncomeTax" then (k, Lean.toJson rt26)
      else (k, v)
    unsupported := (o.unsupported.map fun u =>
      if u.startsWith "rental income taxed under Charging Schedule" then
        "rental income taxed under Charging Schedule para 5 (e) standalone graduated turnover tax (2026: 0 % to K30 000, 4 % to K800 000, 16 % above, Act 17/2025 s. 17 (a)) on household/partnership gross rent; licensed lodges, movable/intangible asset rentals, and commercial-property 16 % VAT not modelled"
      else u) ++
      ["2026: NAPSA ceiling K37 236 a month (4 x NAE K9 309.00, Zambia Government Gazette No. 7861 of 31 Dec 2025, SI Supplement p. 916, First & Fourth Schedules, held verbatim excerpt world/B09-southern-africa/zm/law/s4.json; National Pension Scheme Act No. 72 of 2026 verified Uncommenced on ZambiaLII 2026-11-27)"] }

def k26 : Country :=
  { ZmTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

/- Guards: 420 000 of wages (35 000 a month), age 40: NAPSA 21 000 (2026) / 20 498 (2025) + NHIMA 4 200 = 25 200 / 24 698; income tax equal. Age 18 or 66 -> NHIMA 0. 300 000: equal. -/
def hM : HouseholdLine := { id := "m", adults := [{ age := 40, wages := 420000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hM).employeeSocial == 25200 ∧ (ZmTax.country.computeWith [] hM).employeeSocial == 24698
def hAge18 : HouseholdLine := { id := "a18", adults := [{ age := 18, wages := 100000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hAge18).employeeSocial == 5000 ∧ (ZmTax.country.computeWith [] hAge18).employeeSocial == 5000
def hAge66 : HouseholdLine := { id := "a66", adults := [{ age := 66, wages := 100000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hAge66).employeeSocial == 5000 ∧ (ZmTax.country.computeWith [] hAge66).employeeSocial == 5000
#guard (k26.computeWith [] hM).incomeTax == (ZmTax.country.computeWith [] hM).incomeTax
def hL : HouseholdLine := { id := "l", adults := [{ age := 40, wages := 300000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hL).employeeSocial == (ZmTax.country.computeWith [] hL).employeeSocial
#guard napsa26.amount (37236 * 12) == 22342 ∧ ZmTax.napsa.amount (37236 * 12) == 20498
/- Rental income guards across 2025 (K12 000 zero band) vs 2026 (K30 000 zero band) and K800 000 top band. -/
def hRent20 : HouseholdLine := { id := "r20", adults := [{ age := 40, wages := 0 }], rentalIncome := 20000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hRent20).incomeTax == 320 ∧ (k26.computeWith [] hRent20).incomeTax == 0
def hRent1M : HouseholdLine := { id := "r1m", adults := [{ age := 40, wages := 0 }], rentalIncome := 1000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hRent1M).incomeTax == 63520 ∧ (k26.computeWith [] hRent1M).incomeTax == 62800
def hRentWage : HouseholdLine := { id := "rw", adults := [{ age := 40, wages := 100000 }], rentalIncome := 100000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hRentWage).incomeTax == 9240 + 3520 ∧ (k26.computeWith [] hRentWage).incomeTax == 9240 + 2800

/- Pension exemption guard (ITA Cap. 323 Second Schedule Part IV para 7 (b) & (q), Act 43/2021 s. 11 (c)): 2025 and 2026. -/
def hPen : HouseholdLine := { id := "p", adults := [{ age := 65, wages := 0, pension := 200000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hPen).incomeTax == 0 ∧ (k26.computeWith [] hPen).incomeTax == 0
def hPenWage : HouseholdLine := { id := "pw", adults := [{ age := 65, wages := 85200, pension := 150000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hPenWage).incomeTax == 4800 ∧ (k26.computeWith [] hPenWage).incomeTax == 4800

/- Charitable donation deduction guards (ITA Cap. 323 s. 41 (1) & (4), Act No. 1 of 2009 s. 6: <=15 % of assessable income): 2025 & 2026. -/
def hChar20 : HouseholdLine := { id := "ch20", adults := [{ age := 40, wages := 200000 }], charitable := 20000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hChar20).incomeTax == 38112 ∧ (k26.computeWith [] hChar20).incomeTax == 38112
def hCharCap : HouseholdLine := { id := "chcap", adults := [{ age := 40, wages := 200000 }], charitable := 50000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hCharCap).incomeTax == 34412 ∧ (k26.computeWith [] hCharCap).incomeTax == 34412

/- Persons-with-disability tax credit guards (ITA Cap. 323 s. 14 (2)-(3) & Charging Schedule para 1 (1) (b), Act 24/2022 s. 13 (a): K7 200/yr, non-refundable, per qualifying adult, 2025 & 2026). -/
def hDisFull : HouseholdLine := { id := "d1", adults := [{ age := 40, wages := 100000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("wages", Lean.Json.num 100000), ("disabled", Lean.Json.bool true)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hDisFull).incomeTax == 2040 ∧ (k26.computeWith [] hDisFull).incomeTax == 2040
def hDisCap : HouseholdLine := { id := "d2", adults := [{ age := 40, wages := 85200 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("wages", Lean.Json.num 85200), ("zapdRegistered", Lean.Json.bool true)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hDisCap).incomeTax == 0 ∧ (k26.computeWith [] hDisCap).incomeTax == 0
def hDisCouple : HouseholdLine := { id := "d3", adults := [{ age := 40, wages := 85200 }, { age := 38, wages := 100000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("wages", Lean.Json.num 85200), ("disabled", Lean.Json.bool true)], Lean.Json.mkObj [("age", Lean.Json.num 38), ("wages", Lean.Json.num 100000)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hDisCouple).incomeTax == 9240 ∧ (k26.computeWith [] hDisCouple).incomeTax == 9240
def hDisRent : HouseholdLine := { id := "d4", adults := [{ age := 40, wages := 85200 }], rentalIncome := 100000, raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("wages", Lean.Json.num 85200), ("disabled", Lean.Json.bool true)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmTax.country.computeWith [] hDisRent).incomeTax == 3520 ∧ (k26.computeWith [] hDisRent).incomeTax == 2800

end ZmGlobal.Y2026.Pit

-- S1 13 Dec 2026: PwC WWTS Zambia (last reviewed 25 Nov 2026): "capped at ZMW 3,723.60 monthly (ZMW 1,861.80 each) for the 2026 charge year"; 1 861.80 / 5 % = 37 236 a month.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Zambia Corporate - Other taxes, 2026)
#guard (ZmGlobal.Y2026.Pit.napsa26.ceiling, ZmGlobal.Y2026.Pit.napsa26.sched.rate 1) == (446832, 500)
