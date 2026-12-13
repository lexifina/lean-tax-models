import IeGlobal.Consumption
import TaxKernel.Global2
/-! # IE 2026: fuel excise (builder 5, research reviewer H errata 2026-11-22)
Finance Act 2026 (No. 24 of 2026, 15.7.2026) s. 2 substitutes FA 1999 Sch. 2 three times; the last table (s. 2 (3))
gives petrol / diesel / other heavy oil (gas oil for heating, incl. carbon charge) EUR per 1 000 l by window
(temporary cuts 25.3-1.12.2026; the 1.5.2026 carbon step moved to 14.10.2026). Undated lines take the windows by days
(ExciseRule). VAT (entry 1) and the alcohol / tobacco excise (entry 2, not re-read) are not charged for 2026: listed
not modelled (grade C). Natural gas carbon tax (s. 3: 11.48 -> 12.84 EUR/MWh from 14.10.2026) is not modelled, as in 2025.
-/
namespace IeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def fuel26 : List ExciseRule := [
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 70614, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 25), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 706.14 EUR per 1 000 l to 24.3.2026" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 58418, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 25), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 15), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 584.18 EUR per 1 000 l from 2026-03-25" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 50288, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 15), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 502.88 EUR per 1 000 l from 2026-04-15" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 55979, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 559.79 EUR per 1 000 l from 2026-09-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 62484, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 14), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 624.84 EUR per 1 000 l from 2026-10-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 64219, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 14), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 642.19 EUR per 1 000 l from 2026-10-14" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 68284, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 682.84 EUR per 1 000 l from 2026-11-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 72349, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 723.49 EUR per 1 000 l from 2026-12-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 61576, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 25), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 615.76 EUR per 1 000 l to 24.3.2026" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 45315, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 25), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 15), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 453.15 EUR per 1 000 l from 2026-03-25" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 37185, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 15), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 371.85 EUR per 1 000 l from 2026-04-15" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 43689, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 436.89 EUR per 1 000 l from 2026-09-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 50193, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 14), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 501.93 EUR per 1 000 l from 2026-10-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 52200, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 14), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 522.00 EUR per 1 000 l from 2026-10-14" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 57891, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 578.91 EUR per 1 000 l from 2026-11-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 63583, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 635.83 EUR per 1 000 l from 2026-12-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 21950, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 25), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 219.50 EUR per 1 000 l to 24.3.2026" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 19306, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 25), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 15), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 193.06 EUR per 1 000 l from 2026-03-25" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 15), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-04-15" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-09-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 14), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-10-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 19247, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 14), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 192.47 EUR per 1 000 l from 2026-10-14" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 21615, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 216.15 EUR per 1 000 l from 2026-11-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 23983, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 239.83 EUR per 1 000 l from 2026-12-01" }]

def families : List Family :=
  [{ name := "5111 VAT", covers := [.excise],
     run := fun _ g _ => exciseRuleCharges fuel26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuel26.length == 24
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[0]!).perUnitNum == 70614
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[1]!).perUnitNum == 58418
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[2]!).perUnitNum == 50288
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[3]!).perUnitNum == 55979
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[4]!).perUnitNum == 62484
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[5]!).perUnitNum == 64219
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[6]!).perUnitNum == 68284
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.petrol))[7]!).perUnitNum == 72349
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[0]!).perUnitNum == 61576
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[1]!).perUnitNum == 45315
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[2]!).perUnitNum == 37185
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[3]!).perUnitNum == 43689
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[4]!).perUnitNum == 50193
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[5]!).perUnitNum == 52200
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[6]!).perUnitNum == 57891
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.diesel))[7]!).perUnitNum == 63583
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[0]!).perUnitNum == 21950
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[1]!).perUnitNum == 19306
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[2]!).perUnitNum == 17214
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[3]!).perUnitNum == 17214
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[4]!).perUnitNum == 17214
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[5]!).perUnitNum == 19247
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[6]!).perUnitNum == 21615
#guard ((fuel26.filter (fun r : ExciseRule => r.good == Good.heatingOil))[7]!).perUnitNum == 23983
#guard (fuel26.filter (fun r : ExciseRule => r.good == Good.petrol)).map (·.validFrom) == [none, (some (TaxKernel.Global.CalDay.ymd 2026 3 25)), (some (TaxKernel.Global.CalDay.ymd 2026 4 15)), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), (some (TaxKernel.Global.CalDay.ymd 2026 10 1)), (some (TaxKernel.Global.CalDay.ymd 2026 10 14)), (some (TaxKernel.Global.CalDay.ymd 2026 11 1)), (some (TaxKernel.Global.CalDay.ymd 2026 12 1))]

end IeGlobal.Y2026.Consumption

-- B8 statute tests: begin
/- B8 (wrong-number detection): Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Schedule 2 as substituted
(law/fa2026s2_gl_20260715.txt), EUR per 1,000 litres for each window of 2026: unleaded petrol 706.14 (from 8 October 2025),
584.18 (25 March 2026), 502.88 (15 April), 559.79 (1 September), 624.84 (1 October), 642.19 (14 October), 682.84
(1 November), 723.49 (1 December); heavy oil used as a propellant 615.76, 453.15, 371.85, 436.89, 501.93, 522.00, 578.91,
635.83; other heavy oil 219.50, 193.06, 172.14, 172.14, 172.14, 192.47, 216.15, 239.83 (per litre x 100,000 in the model). -/
-- provenance: statute (Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Schedule 2, law/fa2026s2_gl_20260715.txt)
#guard (IeGlobal.Y2026.Consumption.fuel26.filter (·.good == .petrol)).map (·.perUnitNum) == [70614, 58418, 50288, 55979, 62484, 64219, 68284, 72349]
#guard (IeGlobal.Y2026.Consumption.fuel26.filter (·.good == .diesel)).map (·.perUnitNum) == [61576, 45315, 37185, 43689, 50193, 52200, 57891, 63583]
#guard (IeGlobal.Y2026.Consumption.fuel26.filter (·.good == .heatingOil)).map (·.perUnitNum) == [21950, 19306, 17214, 17214, 17214, 19247, 21615, 23983]
#guard IeGlobal.Y2026.Consumption.fuel26.all (·.perUnitDen == 100000)
#guard (IeGlobal.Y2026.Consumption.fuel26.filter (·.good == .petrol)).map (·.validFrom) == [none, some (TaxKernel.Global.CalDay.ymd 2026 3 25), some (TaxKernel.Global.CalDay.ymd 2026 4 15),
  some (TaxKernel.Global.CalDay.ymd 2026 9 1), some (TaxKernel.Global.CalDay.ymd 2026 10 1), some (TaxKernel.Global.CalDay.ymd 2026 10 14), some (TaxKernel.Global.CalDay.ymd 2026 11 1), some (TaxKernel.Global.CalDay.ymd 2026 12 1)]
#guard [TaxKernel.Global.Good.petrol, .diesel, .heatingOil].all fun gd =>
  (IeGlobal.Y2026.Consumption.fuel26.filter (·.good == gd)).map (fun r => (r.validFrom, r.validTo)) ==
    [(none, some (TaxKernel.Global.CalDay.ymd 2026 3 25)), (some (TaxKernel.Global.CalDay.ymd 2026 3 25), some (TaxKernel.Global.CalDay.ymd 2026 4 15)), (some (TaxKernel.Global.CalDay.ymd 2026 4 15), some (TaxKernel.Global.CalDay.ymd 2026 9 1)), (some (TaxKernel.Global.CalDay.ymd 2026 9 1), some (TaxKernel.Global.CalDay.ymd 2026 10 1)), (some (TaxKernel.Global.CalDay.ymd 2026 10 1), some (TaxKernel.Global.CalDay.ymd 2026 10 14)), (some (TaxKernel.Global.CalDay.ymd 2026 10 14), some (TaxKernel.Global.CalDay.ymd 2026 11 1)), (some (TaxKernel.Global.CalDay.ymd 2026 11 1), some (TaxKernel.Global.CalDay.ymd 2026 12 1)), (some (TaxKernel.Global.CalDay.ymd 2026 12 1), none)]
-- B8 statute tests: end
