import EeGlobal.Consumption
import TaxKernel.Global2

/-!
# EE 2026: käibemaks (5111) and aktsiisid (5121) (y2026 S3)

* Käibemaksuseadus § 15 (1) 24 % all of 2026 (in force from 1. 7. 2025; TEDB VAT EE 2026: 24 %, reduced categories
  unchanged): one period. § 19 (1) 40 000 eurot kept.
* Alkoholi-, tubaka-, kütuse- ja elektriaktsiisi seadus, TEDB EE situation 1. 7. 2026 (secondary, B; the date inside 2026 not read: used for the whole year as the 2025 model used 1. 7. 2025): beer 15,40 EUR per hl and % vol,
  still wine 179,27 EUR / hl, ethyl alcohol 2 281 EUR / hl pure alcohol; cigarettes 123,50 EUR / 1 000 + 30 %, at least
  209,95 EUR (confirmed by 510 SE § 1 p. 6, 9, § 4 lg 2, from 1. 1. 2026: estonia-law 44e3cd725). Fuels (§ 66): unleaded
  petrol 591 and diesel / light heating oil 428 EUR per 1 000 l all of 2026: the 621 / 459 that 510 SE set for 1. 5. 2026
  were cancelled by 857 SE (adopted 15. 4. 2026, in force 1. 5. 2026) (estonia-law 44e3cd725).
-/

namespace EeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global EeGlobal.Consumption

def tedb : String := "TEDB EE situation 1. 7. 2026 (secondary, B; the date inside 2026 not read: used for the whole year as the 2025 model used 1. 7. 2025)"

def vatDated26 : DatedVat :=
  { periods := [{ vat := vat, statute := "Käibemaksuseadus § 15 (1) 24 % (from 1. 7. 2025; 2026: TEDB VAT EE 2026 unchanged), (1¹) 13 %, (2) 9 %; § 19 (1) 40 000 eurot" }],
    undatedSupplies := .split }

def excise : Excise :=
  { rates := EeGlobal.Consumption.excise.rates.map fun r => match r.good with
      | .beer => { r with perUnitNum := 154, perUnitDen := 10, statute := "ATKEAS: beer 15.40 EUR per hl and % vol; " ++ tedb }
      | .wine => { r with perUnitNum := 17927, perUnitDen := 10000, statute := "ATKEAS: still wine 179.27 EUR per hl; " ++ tedb }
      | .spirits => { r with perUnitNum := 2281, perUnitDen := 100, statute := "ATKEAS: ethyl alcohol 2 281 EUR per hl of pure alcohol; " ++ tedb }
      | _ => r }

def cig26 : ExciseRule := { gxDated1 with perUnitNum := 12350, minNum := 20995, validFrom := "", statute := "ATKEAS § 56 lg 1, 1¹: 123.50 EUR per 1 000 cigarettes + 30 % of the maximum retail price, at least 209.95 EUR; " ++ tedb ++ "; 2026 rate in 510 SE § 1 p. 6, 9, § 4 lg 2 (estonia-law 44e3cd725)" }

/-- ATKEAS § 66 lg 1, 6, 7¹ in 2026: the rates in force since 1. 7. 2025 (petrol) and 1. 5. 2025 (diesel, light heating
oil), the 1. 5. 2026 steps of 510 SE cancelled by 857 SE (estonia-law 44e3cd725); no date window: all of 2026. -/
def fuelEv : String := "; 2026: 591 / 428 EUR per 1 000 l all year, the 1. 5. 2026 steps (621 / 459, 510 SE) cancelled by 857 SE, in force 1. 5. 2026 (estonia-law 44e3cd725)"
def fuel26 : List ExciseRule :=
  [{ gxDated3 with validFrom := "", statute := gxDated3.statute ++ fuelEv },
   { gxDated5 with validFrom := "", statute := gxDated5.statute ++ fuelEv },
   { gxDated7 with validFrom := "", statute := gxDated7.statute ++ fuelEv }]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 käibemaks (two rate periods)", covers := [.vat, .excise],
     run := fun args g prev =>
       vatDated26.charges g
       ++ excise.charges g.consumption
       ++ exciseRuleCharges ([cig26] ++ fuel26) g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ([] : List String)

#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 77
#guard EeGlobal.Consumption.excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 70
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 179
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 912
#guard vat.embedded { good := .clothing, amount := 12400 } == 2400

-- fuels: 1 000 l at 591 / 428 / 428 in 2026; the 2025 rules before their steps: 563 (petrol to 30.6.2025),
-- 399 (diesel, light heating oil to 30.4.2025)
#guard fuel26.map (fun r => r.dutyOn { good := r.good, amount := 1700, quantity := 1000000 } {}) == [591, 428, 428]
#guard fuel26.all (fun r => r.validFrom == "" && r.validTo == "")
#guard [gxDated2, gxDated4, gxDated6].map (fun r => r.dutyOn { good := r.good, amount := 1700, quantity := 1000000 } {}) == [563, 399, 399]

end EeGlobal.Y2026.Consumption
