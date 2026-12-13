import EeGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# EE 2026: käibemaks (5111) and aktsiisid (5121)

Official sources (Riigi Teataja XML, in force 2026):
* `europe/ee/law/rt_kms_130122025021.xml` (in force 2026-01-01..2026-09-30, SHA-256 `488b1c8160558d47bcedd6c6ea49545ebcbd5529c032c54db8c268cfdf39baf6`): KMS § 15 (1) `24 %`, (1¹) `13 %`, (2) `9 %`; § 19 (1) `40 000 eurot`.
* `europe/ee/law/rt_atkeas_112072025003.xml` (in force 2026-01-01..2026-04-30, SHA-256 `e2baa5defbecff2efdbe2e689c4cb4101ca503c835d0f970d2e18ad9b391b13f`) and `rt_atkeas_129042026012.xml` (in force 2026-05-01, SHA-256 `c7a17cc7d94ff580d4c01d5195388033ded980e786bb13e3a07f45fd800118b9`):
  - **ATKEAS § 46**: (1) beer `15,40 EUR` per hl and % vol; (4) wine > 6 % vol `179,27 EUR` / hl; (6) ethyl alcohol `22,81 EUR` per hl and % vol (`2 281 EUR` / hl pure alcohol), all from `2026-01-01`.
  - **ATKEAS § 56 (1), (1¹)**: cigarettes `123,50 EUR` / 1 000 + `30 %` of maximum retail price, at least `209,95 EUR` / 1 000 (from `2026-01-01`), components summed before whole-EUR rounding (`cigaretteDue2025`).
  - **ATKEAS § 66 (1), (6), (7¹)**: unleaded petrol `591 EUR` / 1 000 l, diesel `428 EUR` / 1 000 l, light heating oil `428 EUR` / 1 000 l all year (`01.05.2026 jõustuma pidanud muudatus välja jäetud [RT I, 29.04.2026, 1]`).
-/

namespace EeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global EeGlobal.Consumption

def atkeas26 : String := "`rt_atkeas_112072025003.xml` (from 1.1.2026) & `rt_atkeas_129042026012.xml` (from 1.5.2026)"

def vatDated26 : DatedVat :=
  { periods := [{ vat := vat, statute := "Käibemaksuseadus (`rt_kms_130122025021.xml`) § 15 (1) 24 %, (1¹) 13 %, (2) 9 %; § 19 (1) 40 000 eurot (A)" }],
    undatedSupplies := .split }

def excise : Excise :=
  { rates := EeGlobal.Consumption.excise.rates.map fun r => match r.good with
      | .beer => { r with perUnitNum := 154, perUnitDen := 10, statute := "ATKEAS § 46 lg 1: beer 15,40 EUR per hl and % vol (from 1.1.2026; " ++ atkeas26 ++ ", A)" }
      | .wine => { r with perUnitNum := 17927, perUnitDen := 10000, statute := "ATKEAS § 46 lg 4: wine (> 6 % vol) 179,27 EUR per hl (from 1.1.2026; " ++ atkeas26 ++ ", A)" }
      | .spirits => { r with perUnitNum := 2281, perUnitDen := 100, statute := "ATKEAS § 46 lg 6: other alcohol 22,81 EUR per hl and % vol (2 281 EUR / hl pure alcohol, from 1.1.2026; " ++ atkeas26 ++ ", A)" }
      | _ => r }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

def cig26 : ExciseRule := { gxDated1 with perUnitNum := 12350, minNum := 20995, validFrom := none, statute := "ATKEAS § 56 lg 1, 1¹: 123,50 EUR per 1 000 cigarettes + 30 % of maximum retail price, at least 209,95 EUR (from 1.1.2026; " ++ atkeas26 ++ ", A)" }

def cigCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if cig26.appliesTo g.year s x then
      let sx := cig26.scaled g.year s x
      [charge .excise cig26.name sx.1.quantity id (fun _ => cigaretteDue2025 cig26 sx.1)
        (event := "cigarettes") (bearer := .consumer)
        (statute := cig26.statute ++ "; component addition before whole-EUR rounding")]
    else []

def fuelEv : String := "; 2026: 591 / 428 EUR per 1 000 l all year (`rt_atkeas_129042026012.xml` § 66 lg 1, 6, 7¹; RT I, 29.04.2026, 1 cancelled the 1.5.2026 step, A)"
def fuel26 : List ExciseRule :=
  [{ gxDated3 with validFrom := none, statute := gxDated3.statute ++ fuelEv },
   { gxDated5 with validFrom := none, statute := gxDated5.statute ++ fuelEv },
   { gxDated7 with validFrom := none, statute := gxDated7.statute ++ fuelEv }]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 käibemaks (two rate periods)", covers := [.vat, .excise],
     run := fun args g prev =>
       vatDated26.charges g
       ++ excise.charges g.consumption
       ++ cigCharges26 g
       ++ exciseRuleCharges fuel26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .beer || s.good == .wine) then ["5121 EE: ATKEAS § 46 (1¹) small-brewery 50 % rate and § 46 (2) ≤6 % vol wine/fermented-beverage rate not separated"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 EE: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 77
#guard EeGlobal.Consumption.excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 70
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 179
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 912
#guard vat.embedded { good := .clothing, amount := 12400 } == 2400
#guard cigaretteDue2025 cig26 { good := .cigarettes, amount := 5002, quantity := 1000000 } == 1624
#guard cigaretteDue2025 cig26 { good := .cigarettes, amount := 200, quantity := 1000000 } == 209

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuel26.map (fun r => r.dutyOn { good := r.good, amount := 1700, quantity := 1000000 } {}) == [591, 428, 428]
#guard fuel26.all (fun r => r.validFrom == none && r.validTo == none)
#guard [gxDated2, gxDated4, gxDated6].map (fun r => r.dutyOn { good := r.good, amount := 1700, quantity := 1000000 } {}) == [563, 399, 399]

end EeGlobal.Y2026.Consumption
