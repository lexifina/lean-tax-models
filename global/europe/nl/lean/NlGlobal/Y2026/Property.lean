import NlGlobal.Property
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-!
# NL 2026: overdrachtsbelasting (4400) (builder 2, y2026 S3)

Source: Wet op belastingen van rechtsverkeer (BWBR0002740), wetten.overheid.nl geldig op 2026-01-01
(`y2026/research/src/nl/wbr-2026.html`, research `y2026/research/nl.json` entries 11-12):
* art. 14 lid 2: a woning not the buyer's hoofdverblijf 8 % (2025: 10,4 %); lid 3: own hoofdverblijf 2 % (unchanged);
* art. 15 lid 1 onderdeel p 4°: startersvrijstelling waardegrens € 555.000 (2025: € 525.000);
* art. 14 lid 1: other property 10,4 % (unchanged).
-/

namespace NlGlobal.Y2026.Property
open TaxKernel TaxKernel.Global NlGlobal.Property

def d0_26 : TransferDuty := { d0 with firstHomeCap := 555000, additionalBp := 600 }

-- provenance: property (well-formedness of the parameter record)
theorem d0_26_valid : TaxKernel.Global.TransferDuty.wf d0_26 = true := by decide

/-- WBR art. 15 lid 1 onderdeel p: the starter is "een meerderjarige die de leeftijd van 35 jaar nog niet heeft bereikt";
read from the household's first adult. Not a starter: the purchase is taxed as a first home without the exemption. -/
def starterAge (g : CanonGlobal) : Bool :=
  match g.household.adults.head? with
  | some a => 18 ≤ a.age && a.age < 35
  | none => false

def starterPurchases (g : CanonGlobal) : List Purchase :=
  if starterAge g then g.purchases else g.purchases.map fun p => { p with firstHome := false }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 transfer duties", id := some NlGlobal.FamilyIds.fam4400TransferDuties, covers := [.transactions],
     run := fun args g prev =>
       d0_26.charges (starterPurchases g) "WBR art. 14 lid 2 (8 %, 2026 text), lid 3 (2 % own dwelling); art. 15 lid 1 onderdeel p (starters aged 18-34, ≤ € 555.000, 2026 text)"
       ++ d1.charges g.purchases "WBR art. 14 lid 1 (10,4 %; 2026 text unchanged)" }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.any (·.firstHome) then ["startersvrijstelling assumes the buyer never used it; the age (18-34) is the first adult's"] else [])
  ++ (if g.purchases.any (·.additionalHome) then ["a home not occupied by the buyer: 8 % (2 % + 6 points; WBR art. 14 lid 2, 2026)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d0_26.amount { kind := .home, price := 300000, additionalHome := true } == 24000
#guard d0.amount { kind := .home, price := 300000, additionalHome := true } == 31200
#guard d0_26.amount { kind := .home, price := 555000, firstHome := true } == 0
#guard d0.amount { kind := .home, price := 555000, firstHome := true } == 11100
#guard d0_26.amount { kind := .home, price := 555001, firstHome := true } == 11100
#guard d0_26.amount { kind := .home, price := 525001, firstHome := true } == 0
#guard d0_26.amount { kind := .home, price := 200000 } == 4000
#guard d1.amount { kind := .realEstate, price := 200000 } == 20800

end NlGlobal.Y2026.Property
