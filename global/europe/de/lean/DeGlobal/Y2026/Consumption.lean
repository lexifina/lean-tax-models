import DeGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Germany 2026: 5111 Umsatzsteuer, 5121 Energiesteuer and Alkoholsteuer

Sources: `y2026/research/de.json` (germany-law bund/gesetze, Gesetze im Internet consolidated texts, HEAD 2026-11).
* **UStG § 12** (1) 19 %, (2) 7 % unchanged; new **§ 12 (2) Nr. 15**: "Restaurant- und Verpflegungsdienstleistungen,
  mit Ausnahme der Abgabe von Getränken" at 7 % from 1 January 2026 (Steueränderungsgesetz 2025). § 19 (1) 25 000 €.
* **EnergieStG § 2** (1) Nr. 1 b) 654,50 EUR and Nr. 4 b) 470,40 EUR / 1 000 l, (3) Nr. 1 b) 61,35 EUR in the 2026
  text: unchanged.
* **AlkStG § 2 (1)** 1 303 EUR / hl A in the 2026 text: unchanged. **Tabaksteuer**: TabStG § 2 (1) Nr. 1 lit. e for 2026 (below).
-/

namespace DeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

-- Y2026: UStG § 12 (2) Nr. 15 (from 1.1.2026): restaurant and catering services at 7 %
def ust : Vat :=
  { DeGlobal.ust with
    classOf := fun gd => match gd with
      | .restaurants => .reduced
      | _ => DeGlobal.ust.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem ust_valid : TaxKernel.Global.Vat.wf ust = true := by decide

def ustStatute : String := "UStG § 12 (1), (2) Nr. 1 + Anlage 2, Nr. 10, 11, Nr. 15 (Restaurant- und Verpflegungsdienstleistungen, ab 1.1.2026); § 4 Nr. 8, 10, 12, 14, 21"

def consumption : Family :=
  { name := "5111 USt, 5121 EnergieSt", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [ust.basketCharge g.consumption ustStatute])
      ++ DeGlobal.energie.charges g.consumption
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [DeGlobal.ustBusinessCharge ust g "UStG §§ 12, 15, 19 (1) (25 000 €); 2026"] else []) }

/-- AlkStG § 2 (1) only: the 2026 Tabaksteuer was not read. -/
def alcohol : Family :=
  { name := "5121 TabSt, AlkSt", covers := [.excise],
    run := fun _ g _ =>
      (g.consumption.filter (·.good == .spirits)).map fun s =>
        charge .excise DeGlobal.Consumption.spirits.name s.quantity id (fun _ => DeGlobal.Consumption.spirits.duty s)
          (event := "spirits") (bearer := .consumer)
          (statute := DeGlobal.Consumption.spirits.statute ++ "; 2026: unchanged (AlkStG § 2 (1) in the 2026 text)") }

def families : List Family := [consumption, alcohol]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  DeGlobal.Consumption.unsupported args g
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurant spending taken at 7 % (UStG § 12 (2) Nr. 15); beverages served there (19 %) are not separated"] else [])

-- 2026: a restaurant bill of 107 € holds 7 € USt (2025: 119 € holds 19 €)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ust.embedded { good := .restaurants, amount := 107 } == 7
#guard DeGlobal.ust.embedded { good := .restaurants, amount := 119 } == 19
#guard ust.embedded { good := .clothing, amount := 119 } == 19
#guard (alcohol.run [] { id := "g", household := { id := "g" }, consumption := [{ good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 }] } []).map (·.due) == [521]

/-! ## 5121 Tabaksteuer 2026 (builder 4; research reviewer H errata, A)
**TabStG § 2 (1) Nr. 1 lit. e** (version from 1.1.2026): cigarettes 12,28 Cent/Stück + 19,84 % des
Kleinverkaufspreises, mindestens 25,106 Cent/Stück abzüglich der Umsatzsteuer (2025, lit. d: 11,71 Cent, 24,163 Cent).
Lit. e applies to all of 2026 (the GII text of 21.10.2026, after the Gesetz of 19.10.2026, lists only the steps from
2027; BT-Drs. 21/8905 seeks an error fix). -/

def cigarettes26 : ExciseRate :=
  { DeGlobal.Consumption.cigarettes with
    perUnitNum := 1228,
    statute := "TabStG § 2 (1) Nr. 1 lit. e (1.1.2026-31.12.2026): 12,28 Cent/Stück + 19,84 % des Kleinverkaufspreises, mindestens 25,106 Cent/Stück abzüglich der USt" }

/-- Lit. e: the larger of the mixed duty and 25,106 Cent per stick less the VAT in the retail price. -/
def cigaretteDuty26 (s : Spend) : Int :=
  let q := pos s.quantity
  let p := pos s.amount
  let ordinary := q * 1228 * 10 * 119 + p * 1984 * 10000 * 119
  let minimum := q * 25106 * 119 - p * 19 * 100000000
  divR .down (max ordinary minimum) (119 * 100000000)

def tobaccoAlcohol : Family :=
  { name := "5121 TabSt, AlkSt", covers := [.excise],
    run := fun args g prev =>
      (g.consumption.filter (·.good == .cigarettes)).map (fun s => charge .excise cigarettes26.name s.quantity id (fun _ => cigaretteDuty26 s)
          (event := "cigarettes") (bearer := .consumer) (statute := cigarettes26.statute))
      ++ alcohol.run args g prev
      ++ DeGlobal.Consumption.standardBeerCharges g }

-- 1 000 cigarettes: retail 400 €: 122 + 79 = 201 (2025: 117 + 79); retail 300 €: minimum 251 - 47 = 204 (2025: 241 - 47 = 194)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigaretteDuty26 { good := .cigarettes, amount := 400, quantity := 1000000 } == 202
#guard DeGlobal.Consumption.cigaretteDuty { good := .cigarettes, amount := 400, quantity := 1000000 } == 117 + 79
#guard cigaretteDuty26 { good := .cigarettes, amount := 300, quantity := 1000000 } == 203
#guard DeGlobal.Consumption.cigaretteDuty { good := .cigarettes, amount := 300, quantity := 1000000 } == 193
#guard (tobaccoAlcohol.run [] { id := "g", household := { id := "g" }, consumption := [{ good := .cigarettes, amount := 400, quantity := 1000000 }, { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 }] } []).map (·.due) == [202, 521]

end DeGlobal.Y2026.Consumption

-- B9 statute tests: begin (cigarettes 2026, wrong-number detection)
/- B9: TabStG § 2 (1) Nr. 1 lit. e (law/tabstg_2.txt: "e) für den Zeitraum vom 1. Januar 2026 bis zum 14. Februar 2027
12,28 Cent je Stück und 19,84 Prozent des Kleinverkaufspreises, mindestens jedoch 25,106 Cent je Stück abzüglich der
Umsatzsteuer des Kleinverkaufspreises"), UStG § 12 (1) 19 %, on 1 000 000 cigarettes so that every digit of each rate
counts (the existing 1 000-stick guards round the last digits away; whole euros, rounded down as the interface reports):
price 400 000 EUR: 1 000 000 x 0,1228 = 122 800 + 19,84 % x 400 000 = 79 360 -> 202 160 (minimum 251 060 - 400 000 x 19 / 119
= 187 194,45 is lower); price 300 000 EUR: 122 800 + 59 520 = 182 320 < minimum 251 060 - 300 000 x 19 / 119 = 203 160,84
-> 203 160. -/
-- provenance: statute (TabStG § 2 (1) Nr. 1 lit. e, UStG § 12 (1), law/tabstg_2.txt, via anchor anchor_DeGlobal_Y2026_Consumption_cigarettes26)
#guard DeGlobal.Y2026.Consumption.cigaretteDuty26 { good := .cigarettes, amount := 400000, quantity := 1000000000 } == 202160
#guard DeGlobal.Y2026.Consumption.cigaretteDuty26 { good := .cigarettes, amount := 300000, quantity := 1000000000 } == 203160
-- B9 statute tests: end
