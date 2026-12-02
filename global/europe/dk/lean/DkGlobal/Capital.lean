import DkGlobal.Pit

/-!
# DK 2025: Capital family not reached (incomplete)

* 1100 Gains of individuals on shares and property (disposals) (Aktieavancebeskatningsloven; ejendomsavancebeskatningsloven): tried the gains provisions were not read (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)
-/

namespace DkGlobal.Capital
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && g.disposals.any (fun d => d.kind != .bonds) then ["1100 Gains of individuals on shares and property (disposals): not modelled (incomplete: the gains provisions were not read (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed))"] else [])


end DkGlobal.Capital
