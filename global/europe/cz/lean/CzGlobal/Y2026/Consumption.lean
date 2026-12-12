import CzGlobal.Consumption
import TaxKernel.WellFormed

/-! # Czechia 2026: VAT and excise

Official e-Sbírka, Act 353/2003, versions 2025-01-01, 2025-07-01 and 2026-01-01;
the requested 2026-11-01 text resolves to 2026-01-01. Sources, hashes and conditions:
owners/CZ/EXCISE_LAW.md and EXCISE_QUOTES.md.

§ 70 (1): ordinary spirits "41 050 Kč/hl etanolu" in 2026; 2025 "39 100 Kč/hl etanolu".
Act 349/2023, Article LIV point 22 and Article CXIV(g): effective 1 January 2026.
§ 69: "množství lihu menší než 0,005 hl etanolu se zaokrouhluje na 3 desetinná místa".
§ 104 (1): cigarettes "30 %", "2,39 Kč/kus", "celkem nejméně však 4,66 Kč/kus".
§ 104 (3): the components are a "součet"; (7) applies the minimum when greater.
Tax Code 280/2009 § 146 (1): "Daň se zaokrouhluje na celé koruny nahoru";
(3): "Postupné zaokrouhlování ve dvou nebo více stupních je nepřípustné".
The pre-existing VAT and other product definitions are retained.
-/

namespace CzGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def ev : String :=
  "2026: VAT and other product definitions retained; spirits and cigarette provisions separately read in official e-Sbírka"

def spiritsStatute : String :=
  "zákon 353/2003 Sb. §§ 67, 69-70 (2026): více než 1,2 % objemových etanolu; 41 050 Kč/hl etanolu; below 0.005 hl round to three decimal places; zákon 349/2023 čl. LIV bod 22, čl. CXIV(g); daňový řád § 146"

def cigStatute : String :=
  "zákon 353/2003 Sb. § 104 (1) as in force 2026 (e-Sbírka): 30 % + 2,39 Kč/kus, nejméně 4,66 Kč/kus"

def excise : Excise :=
  { CzGlobal.Consumption.excise with
    rates := CzGlobal.Consumption.excise.rates.map fun r =>
      if r.good == .cigarettes then { r with perUnitNum := 239, minNum := 466, statute := cigStatute }
      else if r.good == .spirits then { r with perUnitNum := 41050, perUnitDen := 100, statute := spiritsStatute }
      else r }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- § 104 (3), (4), (7): combine the specific and retail components before final rounding. -/
def cigaretteDue2026 (s : Spend) : Int :=
  let ordinary := divR .up (pos s.quantity * 239 * 10000 + pos s.amount * 3000 * 100 * 1000) (100 * 1000 * 10000)
  let minimum := divR .up (pos s.quantity * 466) (100 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    charge .excise "Spotřební daň z tabákových výrobků (cigarety)" s.quantity id
      (fun _ => cigaretteDue2026 s) (event := "cigarettes") (bearer := .consumer)
      (statute := cigStatute ++ "; § 104 (3), (4), (7); daňový řád § 146")

def spiritsCharges (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .spirits)).map fun s =>
    charge .excise "Spotřební daň z lihu" s.quantity id
      (fun _ =>
        -- § 67 (1): "více než 1,2 % objemových etanolu".
        if s.abvBp <= 120 then 0 else
        let volume := pos s.quantity * pos s.abvBp
        if volume < 5000000 then
          divR .up (((volume + 500000) / 1000000) * 41050) 1000
        else divR .up (volume * 41050) 1000000000)
      (event := "spirits") (bearer := .consumer) (statute := spiritsStatute)

def isYearSpecific (ch : Charge) : Bool := ch.event == "cigarettes" || ch.event == "spirits" || ch.event == "beer" || ch.event == "electricity"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 DPH, 5121 spotřební daně", covers := [.vat, .excise],
     run := fun args g prev =>
       (CzGlobal.Consumption.vatCharges g
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ spiritsCharges g ++ cigaretteCharges g ++ CzGlobal.Consumption.beerCharges g ++ CzGlobal.Consumption.electricityCharges g).map fun ch => if isYearSpecific ch then ch else { ch with statute := ch.statute ++ "; 2026: " ++ ev } }]

-- 2026: 1 000 cigarettes at 5 000 Kč: 1 500 + 2 390 < 4 660 (the minimum binds); at 9 000 Kč: 2 700 + 2 390 = 5 090
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 5090
-- the year boundary: the 2025 definition on the same cases (minimum 4 440; 2 700 + 2 280)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4440
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 4980
-- around the 2026 minimum (7 566,67 Kč): 7 500 Kč binds (2 250 + 2 390 = 4 640 < 4 660), 8 000 Kč does not (4 790)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 8000, quantity := 1000000 } == 4790
-- 2025 at 7 500 Kč: 2 250 + 2 280 = 4 530 > 4 440 (no minimum)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4530
-- Other retained excise definitions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .petrol, amount := 40000, quantity := 1000000 } == 12840
#guard excise.duty { good := .diesel, amount := 40000, quantity := 1000000 } == 9950

end CzGlobal.Y2026.Consumption
