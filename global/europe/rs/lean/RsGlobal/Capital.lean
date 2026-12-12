import RsGlobal.Pit

/-!
# RS 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (Zakon o porezu na dohodak građana čl. 72-72a): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)
-/

namespace RsGlobal.Capital
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.incomes.any (·.kind == .royalty) then ["1100 household royalty income (ZPDG čl. 55-58): not computed because standard deduction depends on copyright category (50 % / 43 % / 34 % per čl. 56(1)), documented actual costs for industrial property (čl. 57(3)), or self-assessed freelancer Model A/B (čl. 55(2), 12b)"] else []) ++
  (if g.entity != .company && g.incomes.any (·.kind == .services) then ["1100 household non-employment service/freelance income (ZPDG čl. 85, 12b): not computed (depends on domestic withholding 20 % after 20 % standard deduction vs self-assessed quarterly Model A/B)"] else [])


end RsGlobal.Capital
