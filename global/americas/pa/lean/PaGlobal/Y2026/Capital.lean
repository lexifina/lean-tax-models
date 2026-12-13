import PaGlobal.Capital

/-! PA 2026: capital income stacked on the PIT (builder 5, errata reviewer L5 pa 0, B). The 2026 PIT is the 1.x model
(`pit := .same`), so the family is rebuilt on that same PIT (PATTERN.md § 2: never `.same` for a stacked family).
Legispan (api/search/norm, Gaceta text per law): Leyes 461-564 of 2025-26 indexed except 501, 529, 530, 540; only Ley 526 de 2026 amends the Código Fiscal income tax (art. 707-F chapter, art. 710 par. 7, art. 762-M), outside arts. 700, 701, 708, 733 and Ley 45 de 1995. -/
namespace PaGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon PaGlobal PaGlobal.Capital

def capF26 : Family :=
  { stackFamily pitOf "1.x model income tax (ISR personas naturales, unchanged for 2026: Código Fiscal arts. 700, 701, 708, 733 untouched by the 2025-26 laws indexed in Legispan, errata reviewer L5 pa 0, B) on household interest, dividends, rentalIncome, capitalGains (stackedTax)" with name := capF.name }

def gi : CanonGlobal :=
  -- stackedTax updates HouseholdLine.raw: the fixture must supply a JSON object, not the default null.
  { id := "g", household := { id := "g", raw := Lean.Json.mkObj [] }, incomes := [{ kind := .interest, amount := 300000 }, { kind := .rent, amount := 100000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capF26.name == capF.name
#guard (capF26.run [] gi []).map (·.due) == (capF.run [] gi []).map (·.due)
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

end PaGlobal.Y2026.Capital
