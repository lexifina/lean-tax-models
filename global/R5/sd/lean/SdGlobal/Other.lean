import TaxKernel.Global

/-! # Sd: headings not levied (P7, cited absences; generated from the registry) -/

namespace SdGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .wealth, why := "4200: not levied per the R5 registry statute map (registry/AFRICA_MENA.json, 2026-11-21: Net wealth tax); (no statute text read for the negative)" },
   { oecd := .estate, why := "4300: not levied per the R5 registry statute map (registry/AFRICA_MENA.json, 2026-11-21: Inheritance/estate and gift tax); (no statute text read for the negative)" }]

end SdGlobal
