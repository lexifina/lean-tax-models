import NiGlobal.Pit

/-!
# NI: property coverage

The X3 transfer module emits estimates. Ley 822 art. 76 names the recipient; art. 84 refers to market value less inherent transfer expenses. Current-year reliefs and registration-specific treatment are not certified here.
-/

namespace NiGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon NiGlobal

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .wealth, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 108: \"Los tributos se crean, modifican y derogan por ley\" (`ni/law/const_articulo-108.md`). no law read in this build levies a recurrent tax on net wealth (laws read include: Ley 822 arts. 109, 127; Ley 822 art. 52 (30 %); Ley 822 arts. 53, 87, 89 (Ley 891 of 2014, Ley 987 of 2019); 1.x model (see its summary.json); Ley 822 arts. 82, 83, 87 (Ley 891, Ley 987); Decreto 975 arts. 11 (2), 16 as reformed by Decreto Presidencial 06-2019)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (!g.transfers.isEmpty) "Gift and inheritance IR estimate: the model uses assessed value when supplied, otherwise market value. Transfer expenses, source, recipient exemptions and registration-specific treatment are not determined (Ley 822 arts. 16, 76, 84, 87)."


end NiGlobal.Property
