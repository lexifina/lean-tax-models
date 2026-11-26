import IeGlobal.Consumption
import TaxKernel.Global2
/-! # IE 2026: fuel excise
Finance Act 2026 (No. 24 of 2026, 15.7.2026) s. 2 substitutes FA 1999 Sch. 2 three times; the last table (s. 2 (3))
gives petrol / diesel / other heavy oil (gas oil for heating, incl. carbon charge) EUR per 1 000 l by window
(temporary cuts 25.3-1.12.2026; the 1.5.2026 carbon step moved to 14.10.2026). Undated lines take the windows by days
(ExciseRule). VAT (entry 1) and the alcohol / tobacco excise (entry 2, not re-read) are not charged for 2026: listed
not modelled (incomplete). Natural gas carbon tax (s. 3: 11.48 -> 12.84 EUR/MWh from 14.10.2026) is not modelled, as in 2025.
-/
namespace IeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def fuel26 : List ExciseRule := [
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 70614, perUnitDen := 100000, validTo := "2026-03-25", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 706.14 EUR per 1 000 l to 24.3.2026" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 58418, perUnitDen := 100000, validFrom := "2026-03-25", validTo := "2026-04-15", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 584.18 EUR per 1 000 l from 2026-03-25" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 50288, perUnitDen := 100000, validFrom := "2026-04-15", validTo := "2026-09-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 502.88 EUR per 1 000 l from 2026-04-15" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 55979, perUnitDen := 100000, validFrom := "2026-09-01", validTo := "2026-10-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 559.79 EUR per 1 000 l from 2026-09-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 62484, perUnitDen := 100000, validFrom := "2026-10-01", validTo := "2026-10-14", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 624.84 EUR per 1 000 l from 2026-10-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 64219, perUnitDen := 100000, validFrom := "2026-10-14", validTo := "2026-11-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 642.19 EUR per 1 000 l from 2026-10-14" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 68284, perUnitDen := 100000, validFrom := "2026-11-01", validTo := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 682.84 EUR per 1 000 l from 2026-11-01" },
  { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 72349, perUnitDen := 100000, validFrom := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: petrol 723.49 EUR per 1 000 l from 2026-12-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 61576, perUnitDen := 100000, validTo := "2026-03-25", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 615.76 EUR per 1 000 l to 24.3.2026" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 45315, perUnitDen := 100000, validFrom := "2026-03-25", validTo := "2026-04-15", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 453.15 EUR per 1 000 l from 2026-03-25" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 37185, perUnitDen := 100000, validFrom := "2026-04-15", validTo := "2026-09-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 371.85 EUR per 1 000 l from 2026-04-15" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 43689, perUnitDen := 100000, validFrom := "2026-09-01", validTo := "2026-10-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 436.89 EUR per 1 000 l from 2026-09-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 50193, perUnitDen := 100000, validFrom := "2026-10-01", validTo := "2026-10-14", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 501.93 EUR per 1 000 l from 2026-10-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 52200, perUnitDen := 100000, validFrom := "2026-10-14", validTo := "2026-11-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 522.00 EUR per 1 000 l from 2026-10-14" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 57891, perUnitDen := 100000, validFrom := "2026-11-01", validTo := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 578.91 EUR per 1 000 l from 2026-11-01" },
  { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 63583, perUnitDen := 100000, validFrom := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: diesel 635.83 EUR per 1 000 l from 2026-12-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 21950, perUnitDen := 100000, validTo := "2026-03-25", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 219.50 EUR per 1 000 l to 24.3.2026" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 19306, perUnitDen := 100000, validFrom := "2026-03-25", validTo := "2026-04-15", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 193.06 EUR per 1 000 l from 2026-03-25" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := "2026-04-15", validTo := "2026-09-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-04-15" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := "2026-09-01", validTo := "2026-10-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-09-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 17214, perUnitDen := 100000, validFrom := "2026-10-01", validTo := "2026-10-14", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 172.14 EUR per 1 000 l from 2026-10-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 19247, perUnitDen := 100000, validFrom := "2026-10-14", validTo := "2026-11-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 192.47 EUR per 1 000 l from 2026-10-14" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 21615, perUnitDen := 100000, validFrom := "2026-11-01", validTo := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 216.15 EUR per 1 000 l from 2026-11-01" },
  { good := .heatingOil, name := "Mineral oil tax (gas oil for heating, incl. carbon charge)", perUnitNum := 23983, perUnitDen := 100000, validFrom := "2026-12-01", statute := "Finance Act 2026 (No. 24 of 2026) s. 2 (3), FA 1999 Sch. 2 as substituted: other heavy oil 239.83 EUR per 1 000 l from 2026-12-01" }]

def families : List Family :=
  [{ name := "5111 VAT", covers := [.excise],
     run := fun _ g _ => exciseRuleCharges fuel26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Excise duties on alcohol and tobacco: carried forward, 2026 unverified (incomplete)"] else [])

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
#guard (fuel26.filter (fun r : ExciseRule => r.good == Good.petrol)).map (·.validFrom) == ["", "2026-03-25", "2026-04-15", "2026-09-01", "2026-10-01", "2026-10-14", "2026-11-01", "2026-12-01"]

end IeGlobal.Y2026.Consumption
