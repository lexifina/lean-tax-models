import AtGlobal.Consumption
import TaxKernel.WellFormed

/-!
# AT 2026: Umsatzsteuer (5111) (builder 2, y2026 S3)

Source: research `y2026/research/at.json` entry 2 (austria-law UStG 1994 at HEAD, § 10 Abs. 1a and § 28 Abs. 69;
BGBl. I Nr. 37/2026; RESEARCH_ERRATA 2026-11-22, grade A): from 2026-07-01 the supply of the basic foods of Anlage 3
(milk, yoghurt, butter, bread, ...) is taxed at 4,9 % instead of 10 %. § 10 Abs. 1 (20 %), Abs. 2 (10 %), Abs. 3
(13 %) are otherwise unchanged in the text read.

Interpretation (BUILD_PROGRESS.md): the basket's `food` good does not say which part is Anlage 3, so the 2026 family
keeps food at 10 % and, for a line dated from 2026-07-01, says that Anlage-3 foods pay 4,9 % (the charge is an upper
bound). The excises the 2025 family books (MinSt, TabSt, AlkSt, BierSt) were not read for 2026 (heated tobacco from
the TEDB only): they are listed grade C.
-/

namespace AtGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global AtGlobal.Consumption

/-- 2026 excises other than tobacco (builder 5, RESEARCH_ERRATA reviewer H2, at 3, 5, 6 unchanged A): RIS OGD API (Fassung vom
22.11.2026): the versions in force of MinStG 2022 § 3, AlkStG 2022 § 2 and BierStG 2022 § 3 began before 2025, so the
2025 rates hold (Mineralölsteuer, Alkoholsteuer, Weinsteuer 0, Biersteuer 2 EUR per hl and degree Plato). Tabaksteuer
(entry 4) is not read for 2026 (TEDB shows a change; TabStG not in austria-law): not charged, grade C. -/
def excise26 : Excise := { excise with rates := excise.rates.filter fun r => r.good != .cigarettes && r.good != .tobaccoOther }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 USt, 5121 MinSt TabSt AlkSt", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption (vatStatute ++ "; 2026: § 10 unchanged except Abs. 1a (4,9 % on Anlage 3 from 2026-07-01, not separated in the basket)")])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise26.charges g.consumption
       ++ exciseRuleCharges [beerRule] g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) && dateKey "2026-07-01" ≤ dateKey (eventDate g) then
    ["5111 USt 2026: basic foods of Anlage 3 pay 4,9 % from 2026-07-01 (UStG § 10 Abs. 1a); the basket's food is taken at 10 % (upper bound, grade B)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["5121 Tabaksteuer: 2026 not modelled (grade C: TabStG 2026 rates not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["Biersteuer by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no Biersteuer"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurants taken at 10 % (§ 10 (2) Z 1 lit. b); drinks outside Anlage 1 (alcohol, most soft drinks) are 20 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .recreation) then ["recreation taken at 20 %; theatre, cinema, museums, swimming baths are 13 % (§ 10 (3))"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 110 } == 10
#guard vat.embedded { good := .clothing, amount := 120 } == 20

-- builder 5: excises 2026 = 2025 (MinStG, AlkStG, BierStG unchanged); tobacco dropped
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .petrol, amount := 2000, quantity := 1000000 } == excise.duty { good := .petrol, amount := 2000, quantity := 1000000 }
#guard excise26.duty { good := .spirits, amount := 3000, quantity := 100000, abvBp := 4000 } == 480
#guard (excise26.rates.filter (·.good == .cigarettes)).isEmpty && (excise.rates.filter (·.good == .cigarettes)).length == 1

end AtGlobal.Y2026.Consumption
