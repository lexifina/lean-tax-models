import LvGlobal.Pit

/-!
# LV 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (Likums par iedzīvotāju ienākuma nodokli 11.9 pants): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma (pass 6)
Source: PwC Worldwide Tax Summaries, Latvia, Individual - Income determination, accessed 2025-07-08 (an archived copy; `law/pwc_indincome_wb2025.txt`).
* capital assets (real estate, shares, fund units, debentures, IP, virtual currency): 25,5 %; deals begun by 31.12.2024: 20 % on notification
-/

namespace LvGlobal.Capital
open TaxKernel TaxKernel.Global

def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds)
def p6cgSecTax (b : Int) : Int := (Schedule.flat 2550).tax {} b

def securitiesStatute : String := "IIN likums 2. pants, 11.⁹ panta 1., 2., 8.–10. daļa, 15. panta 5. daļa"

def securitiesNetByOwner (g : CanonGlobal) : List Int :=
  let securities := g.disposals.filter p6cgSecSel
  (List.range g.household.adults.length).map fun owner =>
    pos (isum ((securities.filter (fun disposal => disposal.person == owner)).map (·.gain)))

def p6cgSurtax (g : CanonGlobal) (household : HouseholdLine) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household || household.capitalGains != 0 then [] else
  let bases := securitiesNetByOwner g
  if bases.all (· == 0) then [] else
  let incomes := (LvTax.persons household).map LvTax.Person.surtaxIncome
  let pairs := incomes.zip bases
  let excess (income : Int) := pos (income - LvTax.surtaxThreshold)
  let tax (income : Int) := LvTax.cents (LvTax.surtax.ticks income)
  let before := LvTax.toEur (isum (incomes.map tax))
  let after := LvTax.toEur (isum (pairs.map fun (income, gain) => tax (income + LvTax.eur gain)))
  if after ≤ before then [] else
    let base := isum (pairs.map fun (income, gain) => excess (income + LvTax.eur gain) - excess income)
    [flatCharge .pit "Iedzīvotāju ienākuma nodokļa papildu likme (securities)" (after - before)
      (base := LvTax.toEur base) (event := s!"disposals {g.year}") (onDisposal := true) (statute := "IIN likums 15.¹ panta 1., 2. daļa")]

def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  if !(g.disposals.any (fun disposal => p6cgSecSel disposal && decide (disposal.person < g.household.adults.length))) then [] else
    let bases := securitiesNetByOwner g
    [charge .pit "Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma (securities)"
      (isum bases) id (fun _ => isum (bases.map p6cgSecTax))
      (event := s!"disposals {g.year}") (onDisposal := true) (statute := securitiesStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["LV 1100 Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma: PwC WWTS Individual - Income determination, 2025-07-08 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (·.kind.isRealEstate) then ["1100 real estate gains (25,5 %; the declared-residence home exemption) not modelled: the exemption's conditions are not in the B source"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])
  ++ (if g.entity == .company && g.disposals.any p6cgSecSel then
    ["1100 personal securities tax does not apply to companies; corporate treatment of the disposal is not modelled here"] else [])
  ++ (if g.entity == .household && g.disposals.any (fun disposal => p6cgSecSel disposal && decide (g.household.adults.length ≤ disposal.person)) then
    ["1100 securities disposal with no matching adult not computed"] else [])
  ++ (if (g.year == 2025 || g.year == 2026) && g.entity == .household && g.household.capitalGains != 0 && g.disposals.any p6cgSecSel then
    ["1100 additional rate: combined aggregate and itemized capital gains not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax 100000 == 25500

end LvGlobal.Capital
