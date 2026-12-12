import UzGlobal.Property
import TaxKernel.WellFormed

/-!
# Uzbekistan 2026: property tax of individuals (4100)

Builder 6 (errata reviewer M uz 10). Tax Code (ZRU-599) as consolidated on lex.uz, fetched 2026-11-22
(`y2026/workB/fetch/uz/tc.html.txt`): **art. 422 part 1** as replaced by Law ЗРУ-1108 of 25.12.2025 (from 1.1.2026):
dwellings, flats, dachas up to 200 m² "0,36" % (2025: 0.34); urban dwellings 200-500 m² 0.48 % (0.45), above 500 m²
0.64 % (0.6); other settlements above 200 m² 0.48 % (0.45); business-use or let objects and non-residential property
1.5 % (unchanged). **art. 420 part 2** paragraphs 4-5 added by ЗРУ-1122 (17.03.2026) concern state property bought in
instalments (not an input); the 42 million soum floor stays (not applied, as in 2025). Homes are taken at the up-to-200 m²
rate (floor area not in the canonical asset).
-/

namespace UzGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def prop26 : PropertyTax := { UzGlobal.Property.prop0 with homeSched := some (Schedule.flat 36) }

-- provenance: property (well-formedness of the parameter record)
theorem prop26_valid : TaxKernel.Global.PropertyTax.wf prop26 = true := by decide

def fam26 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      prop26.charges g.assets "Tax Code arts. 419, 420, 422 (art. 422 part 1 as replaced by ЗРУ-1108 of 25.12.2025, from 1.1.2026: dwellings to 200 m² 0.36 %, business-use or let objects 1.5 %)" (level := .local) }

def families26 : List Family := [fam26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home) then ["4100: homes taken at 0.36 % (up to 200 m²): 0.48 %/0.64 % for larger homes (art. 422 as replaced by ЗРУ-1108), the 42 million soum floor on the base (art. 420), regional coefficients and the art. 421 exemptions not applied"] else [])
  ++ (if g.assets.any (fun a => a.kind == .realEstate) then ["4100: other real estate taken as non-residential or let property at 1.5 % (art. 422)"] else [])
  ++ (if g.assets.any (fun a => a.kind == .land) then ["land tax (Tax Code ch. 62): 2026 not modelled (grade C)"] else [])

-- a home of 100 000 000: 0.36 % in 2026 (360 000), 0.34 % in 2025; non-residential 1.5 % both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 100000000 }] } []).map (·.due) == [360000]
#guard (UzGlobal.Property.fam0.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 100000000 }] } []).map (·.due) == [340000]
#guard (fam26.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .realEstate, value := 100000000 }] } []).map (·.due) == [1500000]
#guard (UzGlobal.Property.fam0.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .realEstate, value := 100000000 }] } []).map (·.due) == [1500000]

end UzGlobal.Y2026.Property
