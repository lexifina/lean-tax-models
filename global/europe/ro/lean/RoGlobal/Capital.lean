import RoGlobal.Pit

/-!
# RO 2025: Capital family not reached (incomplete)

* 1100 Gains of individuals on shares and property (disposals) (Codul fiscal art. 94-97 (câștiguri din transferul titlurilor de valoare), art. 111): tried the gains provisions were not read (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Impozit pe câștigul din transferul titlurilor de valoare
Source: PwC Worldwide Tax Summaries, Romania, Individual - Income determination, accessed 2025-05-31 (archived copy).
* shares: net gain (price - acquisition price - broker fees) 10 %
-/

namespace RoGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Codul fiscal art. 94-96 (10 % for 2025) -/
def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
/-- Fiscal Code art. 123 (1^2): "cotei de 10%" for 2025; "cotei de 16%" for 2026.
Law 239/2025 XII(16), XIII(2)(b): "începând cu veniturile aferente anului 2026".
Official held versions 2025-11-25 / 2026-11-22: legislatie.just.ro/Public/DetaliiDocument/171282.
Hashes, operative text and annual-regime conditions-/
def p6cgSecTax (b : Int) (year : Nat := 2025) : Int :=
  (Schedule.flat (if year == 2026 then 1600 else 1000)).tax {} b
/-- Fiscal Code art. 58, both 2025 and 2026: "persoanele fizice rezidente"
(and the listed nonresident natural persons) are the taxpayers under Title IV.
Companies are outside this personal-income family; their supplied profit is handled
under Title II (art. 13 and 19). Official text: legislatie.just.ro/Public/DetaliiDocument/171282;

Source versions, hashes and conditions:, entity scope. -/
def p6cgCharges (g : CanonGlobal) (year : Nat := 2025) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Impozit pe câștigul din transferul titlurilor de valoare (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals) year) (event := "disposals " ++ toString year) (statute := if year == 2026 then "Codul fiscal art. 96, 119, 123 (1^2): 16% annual assessment for 2026; Legea 239/2025 XII(16), XIII(2)(b)" else "Codul fiscal art. 94-96 (10 % for 2025)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Impozit pe câștigul din transferul titlurilor de valoare", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["RO 1100 Impozit pe câștigul din transferul titlurilor de valoare: PwC WWTS Individual - Income determination, 2025-05-31 (archived copy)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (·.kind.isRealEstate) then ["1100 the tax on real estate transfers (1 %/3 % of value, Codul fiscal art. 111) is not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 10000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end RoGlobal.Capital
