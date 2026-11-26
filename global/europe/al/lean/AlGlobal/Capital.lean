import AlGlobal.Pit

/-!
# AL 2025 and 2026: gains of individuals on shares and property (1100), (2026-11-23)

PwC Albania (individual taxes, reviewed 22.7.2026, after Ligji 81/2025 in force 30.1.2026): capital gains on shares 15 % of the sale price less the purchase price (or nominal value); real-estate transfers 15 % of the gain; Ligji 29/2023 already set 15 % in 2025. The articles themselves were not read.
Modelled: every disposal of shares (listed and unlisted) and real estate (home, realEstate, land) by a household is taxed at 15 % on its positive gain
(proceeds less cost and costs). Not read, so not applied (an upper bound, listed): exemptions (a main home, holding
periods), the offset of losses, the timing of the charge. Other disposals (deposits, pension funds, business assets,
other): not taxed by this family, listed. Replaces the incomplete note.
-/

namespace AlGlobal.Capital
open TaxKernel TaxKernel.Global

def name : String := "Tatimi mbi fitimin kapital (15 %)"
def statute : String := "Ligji nr. 29/2023 për tatimin mbi të ardhurat: capital gains on shares (sale price less purchase price) and on transfers of real estate 15 % (PwC Albania, individual income determination, 22.7.2026)"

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
    ["1100 Tatimi mbi fitimin kapital (15 %): exemptions (main home, holding periods) and the offset of losses not read: none applied (an upper bound)"] else [])
  ++ (if g.entity == .household && g.disposals.any (fun d => !inScope d) then
    ["1100 Tatimi mbi fitimin kapital (15 %): disposals of other assets not taxed by this family (not read)"] else [])

#guard tax 100000 == 15000
#guard gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }] == 190000
#guard tax (gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }]) == 28500
-- a loss is not offset; out-of-scope disposals are not taxed
#guard gains [{ kind := .unlistedShares, proceeds := 100000, cost := 150000 }, { kind := .land, proceeds := 200000, cost := 100000 }] == 100000
#guard gains [{ kind := .deposits, proceeds := 100000, cost := 50000 }, { kind := .pensionFund, proceeds := 100000, cost := 50000 }] == 0
#guard (charges { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [60000]
#guard (charges { id := "h", household := { id := "h" } }).length == 0

end AlGlobal.Capital
