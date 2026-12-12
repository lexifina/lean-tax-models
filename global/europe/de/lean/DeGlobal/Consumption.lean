import DeGlobal.Pit
import TaxKernel.Global2

/-!
# Germany 2025: tobacco and spirits duties (5121), added to the pilot's Umsatzsteuer and Energiesteuer

Sources: gesetze-im-internet.de as archived by the Internet Archive in 2025 (`de/law/tabstg_2.html` capture
2025-05-30, `alkstg_2.html` 2025-02-15, `bierstg_2.html` 2025-01-23; sha256 in `law/SHA256SUMS`).
* **TabStG § 2 (1) Nr. 1 lit. d**: cigarettes "für den Zeitraum vom 1. Januar 2025 bis zum 31. Dezember 2025 11,71 Cent
  je Stück und 19,84 Prozent des Kleinverkaufspreises, mindestens jedoch 24,163 Cent je Stück abzüglich der
  Umsatzsteuer des Kleinverkaufspreises der zu versteuernden Zigarette".
* **AlkStG § 2 (1)**: "Sie beträgt für einen Hektoliter reinen Alkohols (hl A) ... als Regelsatz 1 303 Euro."
* **BierStG § 2 (1)**: ordinary beer duty in 2025 and 2026 uses canonical platoBp and whole-degree classes; producer reductions require separate facts.
The pilot's VAT (`DeGlobal.ust`, UStG § 12) is the VAT deducted inside the cigarette minimum.
-/

namespace DeGlobal.Consumption
open TaxKernel TaxKernel.Global

def cigarettes : ExciseRate :=
  { good := .cigarettes, name := "Tabaksteuer (Zigaretten)", perUnitNum := 1171, perUnitDen := 10000, adValoremBp := 1984,
    statute := "TabStG § 2 (1) Nr. 1 lit. d: 11,71 Cent/Stück + 19,84 % des Kleinverkaufspreises, mindestens 24,163 Cent/Stück abzüglich der USt" }

/-- §2(1)1d: sum11.71cents/stick+19.84%retail; minimum24.163cents/stick lessVAT.
Read officialtext https://www.gesetze-im-internet.de/tabstg_2009/__2.html .
Keep fractional amounts through each formula, then reportwholeEUR under the existing interface. -/
def cigaretteDuty (s : Spend) : Int :=
  -- Preserve the fractional components through the statutory sum and VAT deduction.
  -- The interface reports whole EUR, so floor only the final duty of each alternative.
  let ordinary := divR .down (pos s.quantity * 1171 + pos s.amount * 1984 * 1000) 10000000
  let minimum := divR .down (pos (pos s.quantity * 24163 * 119 - pos s.amount * 19 * 100000000)) (119 * 100000000)
  max ordinary minimum

def spirits : ExciseRate :=
  { good := .spirits, name := "Alkoholsteuer", perUnitNum := 1303, perUnitDen := 100, onPureAlcohol := true,
    statute := "AlkStG § 2 (1): 1 303 EUR / hl A (Regelsatz)" }

def charges (xs : List Spend) : List Charge :=
  (xs.filter (·.good == .cigarettes)).map (fun s => charge .excise cigarettes.name s.quantity id (fun _ => cigaretteDuty s)
      (event := "cigarettes") (bearer := .consumer) (statute := cigarettes.statute))
  ++ (xs.filter (·.good == .spirits)).map (fun s => charge .excise spirits.name s.quantity id (fun _ => spirits.duty s)
      (event := "spirits") (bearer := .consumer) (statute := spirits.statute))

/-- BierStG §2(1), national rule in force in 2025 and 2026; consolidated text last amended
2 December 2024, fetched 26 November 2026 from
https://www.gesetze-im-internet.de/bierstg_2009/__2.html (source hash in owners/DE/BEER_INPUT.json).
"Die Biersteuer beträgt für einen Hektoliter (hl) Bier 0,787 Euro je Grad Plato";
"Bruchteile eines Grades (Nachkommastellen) bleiben außer Betracht."
The ordinary tariff applies without an election. A stated other tariff requires its own producer facts.
Canonical quantity is mL and platoBp is degree Plato times 100. -/
def standardBeerReady (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  (g.year == 2025 || g.year == 2026) && s.good == .beer &&
    (x.sub.isEmpty || x.sub == "standardRate") && x.platoBp > 0

def standardBeerCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (s, x) =>
    if standardBeerReady g s x then
      some (charge .excise "Biersteuer (Regelsatz)" s.quantity id
        (fun q => divR .down (pos q * (x.platoBp / 100) * 787) 100000000)
        (event := if x.sub.isEmpty then "beer; ordinary tariff" else "beer; declared standard tariff") (bearer := .consumer)
        (statute := "BierStG2(1):0.787EUR/hl/wholedegreePlato; https://www.gesetze-im-internet.de/bierstg_2009/__2.html"))
    else none

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5121 TabSt, AlkSt", covers := [.excise],
     run := fun args g prev =>
       charges g.consumption ++ standardBeerCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["DE 5121 (Europe builder): TabStG § 2 and AlkStG § 2 as archived 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if DeGlobal.ustNeedsDatedSales g then ["5111: UStG § 19 (1) current-year turnover exceeds 100000 EUR with prior-year eligibility: ordinary VAT charged on the turnover above 100000 EUR (supplies from the crossing on); the crossing supply is taxable in full, so dated supplies would give a charge higher by at most that supply's part below the limit"] else []) ++
  (if (consumptionX g).any (fun (s, x) => s.good == .beer && !standardBeerReady g s x) then
    ["Biersteuer: ordinary 2025/2026 tariff requires platoBp; a stated other tariff is not computed"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => standardBeerReady g s x && x.sub.isEmpty) then
    ["Biersteuer: ordinary taxable consumption in the national tax territory is assumed; producer relief (BierStG §2(2)-(6)), exemptions and suspension require facts not represented"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["still wine bears no excise; Schaumweinsteuer and Zwischenerzeugnisse not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["cigars, fine-cut and other tobacco not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigaretteDuty { good := .cigarettes, amount := 400, quantity := 1000000 } == 117 + 79
-- At0.30EUR/stick the minimum binds: floor(241.63-300*19/119)=193; TabStG2(1)1d.
#guard cigaretteDuty { good := .cigarettes, amount := 300, quantity := 1000000 } == 193
#guard spirits.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 521

end DeGlobal.Consumption
