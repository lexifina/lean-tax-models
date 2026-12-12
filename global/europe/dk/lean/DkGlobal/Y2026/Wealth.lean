import DkGlobal.Wealth
import TaxKernel.WellFormed

/-!
# DK 2026: boafgift og tillægsboafgift (4300) (builder 2, y2026 S3)

Source: research `y2026/research/dk.json` entry 16 (A): boafgiftsloven § 6, stk. 1 bundfradrag 392 300 kr. for 2026
(2025: 346 000 kr.). The rates (boafgift 15 %, tillægsboafgift 25 % of the remainder: 36,25 % in all) are those of the
2025 model (not re-read: the family is grade B, as in 2025).
-/

namespace DkGlobal.Y2026.Wealth
open TaxKernel TaxKernel.Global DkGlobal.Wealth

def bo26 : InheritanceTax :=
  { p6bo with classes := [{ allowance := 392300, sched := Schedule.flat 1500 }, { allowance := 392300, sched := Schedule.flat 3625 }] }

-- provenance: property (well-formedness of the parameter record)
theorem bo26_valid : TaxKernel.Global.InheritanceTax.wf bo26 = true := by decide

/-- f29 correction (2026-11-26): the 2025 gaveafgift (ot6) was not on the 2026 key. Boafgiftsloven §§ 22-23; the 2026
amount from Skattestyrelsen, https://skat.dk/borger/gaver-gevinster-og-legater/gaver-saa-meget-maa-du-give (fetched
2026-11-26): "Du kan frit give gaver op til 80.600 kr. i 2026 (76.900 kr. i 2025)", "Gaveafgiften er som hovedregel
15 %"; its 2026 examples: 100.000 kr. -> 2.910 kr., 500.000 kr. -> 62.910 kr. Same relations as the 2025 rule. -/
def gift26 : InheritanceTax :=
  { p6gift with classes := [{ allowance := 80600, sched := Schedule.flat 1500 }] }

-- provenance: property (well-formedness of the parameter record)
theorem gift26_valid : TaxKernel.Global.InheritanceTax.wf gift26 = true := by decide

def giftCharges26 (g : CanonGlobal) : List Charge :=
  gift26.charges (g.transfers.filter fun t => t.kind == .gift &&
    ([Relation.spouse, .child, .grandchild, .parent].contains t.relation))
    "Boafgiftsloven §§ 22–23; 2026 annual allowance DKK 80 600 (Skattestyrelsen 2026 table); spouse exempt"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Boafgift og tillægsboafgift", covers := [.estate],
     run := fun args g prev =>
       bo26.charges (g.transfers.filter (·.kind == .inheritance)) "boafgiftsloven: boafgift 15 %, tillægsboafgift 25 % of the remainder for other heirs; bundfradrag DKK 392 300 (§ 6, stk. 1, 2026)" ++ giftCharges26 g }]

def unsupported (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.kind == .inheritance) then ["4300 the DKK 392 300 bundfradrag belongs to the estate; it is applied per recipient here; charities and the cohabitant rule not modelled"] else [])
  ++ (if giftFactsMissing g
    then ["4300 gifts outside the priced close-family classes need kinship/cohabitation or ordinary income-tax facts"] else [])
  ++ (if g.transfers.any (fun t => t.kind == .gift && !t.prior.isEmpty)
    then ["4300 same-calendar-year gifts and earlier paid duty must be aggregated by donor and recipient"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gift26.tax { kind := .gift, value := 100000, relation := .child } == 2910
#guard gift26.tax { kind := .gift, value := 500000, relation := .child } == 62910
#guard gift26.tax { kind := .gift, value := 80600, relation := .child } == 0
#guard bo26.tax { kind := .inheritance, value := 1000000, relation := .child } == 91155
#guard p6bo.tax { kind := .inheritance, value := 1000000, relation := .child } == 98100
#guard bo26.tax { kind := .inheritance, value := 392300, relation := .child } == 0
#guard p6bo.tax { kind := .inheritance, value := 392300, relation := .child } > 0
#guard bo26.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 220291
#guard bo26.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0

end DkGlobal.Y2026.Wealth
