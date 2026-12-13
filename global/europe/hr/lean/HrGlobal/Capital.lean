import HrGlobal.Pit

/-!
# HR 1100: resident individuals' gains on securities (2025 and 2026)

`household.capitalGains` represents long-held listed shares in the household contract.
For a sale to an unrelated buyer, enter the transaction in the top-level `disposals` list,
with its kind, proceeds, cost and holding period, rather than entering the same gain twice.
Zakon o porezu na dohodak, NN 115/2016 čl. 67 st. 1, 2, 8: “nakon dvije godine od dana nabave”.
NN 114/2023 čl. 28 amends čl. 70 st. 4: “od 10 %” is replaced by “od 12 %”.
The family-transfer exemption and real-estate disposal rules are not implemented here.
-/

namespace HrGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Zakon o porezu na dohodak (capital gains on financial assets 12 %; exempt after two years of holding) -/
/- Zakon o porezu na dohodak čl. 94 st. 3 (NN115/2016, unchanged in the seven
read amendments through NN152/2024; applied in both 2025 and 2026):
"financijske imovine stečene od 1. siječnja 2016." Known earlier acquisition
years are outside this charge; absent year 0 retains the existing input reading.
Official original: https://narodne-novine.nn.hr/eli/sluzbeni/2016/115/2525
SHA256 5b7926a4912804e7fd54a45d056894ae4e0ca3042bb98b7a5191a9856bfa0c83. -/
def p6cgSecSel (d : Disposal) : Bool :=
  (d.kind.isShares || d.kind == .bonds) && d.heldMonths < 24 &&
    (d.acquiredYear == 0 || d.acquiredYear ≥ 2016)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 1200).tax {} b
def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Porez na dohodak od kapitalnih dobitaka (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals 2025") (onDisposal := true) (statute := "Zakon o porezu na dohodak čl. 2 st. 1, čl. 67 st. 1-3, 8, čl. 70 st. 4, čl. 94 st. 3 (NN 115/2016, NN 114/2023 čl. 28: 12 %; oslobođeno nakon 2 godine)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Porez na dohodak od kapitalnih dobitaka", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["HR 1100 securities disposals: Zakon o porezu na dohodak čl. 67 st. 1, 2, 8 and čl. 70 st. 4 (NN 115/2016; NN 114/2023 čl. 28)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.household.capitalGains != 0 then ["1100 household.capitalGains represents long-held listed shares (ZPD čl. 67 st. 8); report a shorter-held sale instead in top-level disposals with kind, proceeds, cost and heldMonths"] else [])
  ++ (if g.disposals.any (·.kind.isRealEstate) then ["1100 1100 real estate gains (income from property, taxable within 2 years) not modelled: the B source gives no rate"] else [])
  ++ (if !g.disposals.isEmpty then ["1100 the B source's family-transfer exemption is not applied (disposals are taken as sales to third parties)"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 12000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 24 }] == 0
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p6cgCharges { (default : CanonGlobal) with entity := .company, disposals := [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }] }).isEmpty

end HrGlobal.Capital
