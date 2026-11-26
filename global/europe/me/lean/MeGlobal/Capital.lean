import MeGlobal.Pit

/-!
# ME 2025 and 2026: gains of individuals on shares and property (1100), (2026-11-23)

Poreska uprava, Zakon o porezu na dohodak fizičkih lica (published 12.1.2026, consolidated through 160/25), čl. 37f(1): „akcije i druge vlasničke hartije od vrijednosti”; ordinary debt securities are not equity securities. Čl. 50a: „godišnje po stopi od 15%”. Scope unchanged by the May 2026 amendment (čl. 1–2). Both tax years.
Modelled: every disposal of real estate (home, realEstate, land) and equity interests (listedShares, unlistedShares) by a household is taxed at 15 % on its positive gain
(proceeds less cost and costs). Not read, so not applied (an upper bound, listed): exemptions (a main home, holding
periods), the offset of losses, the timing of the charge. Other disposals (deposits, pension funds, business assets,
other): not taxed by this family, listed. Replaces the incomplete note.
-/

namespace MeGlobal.Capital
open TaxKernel TaxKernel.Global

def name : String := "Porez na kapitalni dobitak (15 %)"
def statute : String := "Zakon o porezu na dohodak fizičkih lica čl. 37a(1), 37f(1), 50a: real estate and equity gains; 15 % annually"

/-- The disposals the tax reaches. -/
def inScope (d : Disposal) : Bool := d.kind.isShares || d.kind.isRealEstate

/-- Each positive gain of an in-scope disposal (losses are not offset: the rule was not read). -/
def gains (ds : List Disposal) : Int := isum ((ds.filter inScope).map fun d => pos d.gain)

def tax (x : Int) : Int := divR .down (1500 * pos x) BP

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (g.disposals.filter inScope).isEmpty then [] else
  [charge .pit name (isum ((g.disposals.filter inScope).map (·.gain))) (fun _ => gains g.disposals) tax
     (event := "disposals") (statute := statute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Gains of individuals on shares and property (G1)", covers := [],
     run := fun args g prev => charges g }]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && !(g.disposals.filter inScope).isEmpty then
    ["1100 Porez na kapitalni dobitak (15 %): exemptions (main home, holding periods) and the offset of losses not read: none applied (an upper bound)"] else [])
  ++ (if g.entity == .household && g.disposals.any (fun d => !inScope d && d.kind != .bonds) then
    ["1100 Porez na kapitalni dobitak (15 %): disposals of other assets not taxed by this family (not read)"] else [])

#guard tax 100000 == 15000
#guard gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }] == 190000
#guard tax (gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }]) == 28500
-- a loss is not offset; out-of-scope disposals are not taxed
#guard gains [{ kind := .unlistedShares, proceeds := 100000, cost := 150000 }, { kind := .land, proceeds := 200000, cost := 100000 }] == 100000
#guard gains [{ kind := .deposits, proceeds := 100000, cost := 50000 }, { kind := .pensionFund, proceeds := 100000, cost := 50000 }] == 0
#guard (charges { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [60000]
#guard (charges { id := "h", household := { id := "h" } }).length == 0

end MeGlobal.Capital
