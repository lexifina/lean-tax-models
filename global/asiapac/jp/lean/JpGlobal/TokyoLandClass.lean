import JpGlobal.Property

/-!
# Tokyo recurrent land classification, FY2025 and FY2026

Local Tax Act supplementary17(1)(1)-(4), independent official2025/2026 texts.
FY2026 Governor remission instrument sections1,2,4,5,6: section1 defines
nonresidential land as residential-excluded building land. An actual lawful
grant therefore supplies that classification when no contrary facts are given.
Sources/words/versions/hashes/conditions:
cover/Y26D/sources/jp_tokyo_land_class_2025_2026_read.json and
cover/Y26D/sources/jp_tokyo_land_class_grant_2026_read.json.
Generated input: cover/Y26D/generator_inputs/jp_tokyo_land_class_grant.json.

Ordinary ungranted parcels require jpRecurrentLandClass and jpAgriculturalStatus.
The latter records not paddy/field, actual Agricultural Land Act4(1)/5(1)
permission, or BOTH no permit requirement and the prescribed exception.
No conversion history is inferred. Farmland/unknown/conflicting facts are
uncomputed. The existing smallNonResidentialRelief flag means a lawful granted
remission, not a claim or application; the proof from it is FY2026 only.
-/

namespace JpGlobal.TokyoLandClass
open TaxKernel TaxKernel.Global Lean

def fieldsSupplied (j : Json) : Bool :=
  match j.getObjVal? "jpRecurrentLandClass", j.getObjVal? "jpAgriculturalStatus" with
  | .error _, .error _ => false
  | _, _ => true

def granted (j : Json) : Bool :=
  match j.getObjVal? "smallNonResidentialRelief" with
  | .ok (.bool true) => true
  | _ => false

def explicitCommercial (j : Json) : Bool :=
  !(boolField j "residential") &&
    ["nonResidentialBuildingLand", "buildingComparableLand"].contains (strField j "jpRecurrentLandClass") &&
    ["notPaddyOrField", "conversionPermitted", "conversionPermissionExemptPrescribed"].contains
      (strField j "jpAgriculturalStatus")

def grantConflict (year : Int) (j : Json) : Bool :=
  year == 2026 && granted j &&
    (boolField j "residential" ||
      (fieldsSupplied j && (!(explicitCommercial j) || strField j "jpRecurrentLandClass" != "nonResidentialBuildingLand")))

def commercial (year : Int) (j : Json) : Bool :=
  !(boolField j "residential") && !(grantConflict year j) &&
    (explicitCommercial j || (year == 2026 && granted j && !(fieldsSupplied j)))

def blocked (year : Int) (a : Asset) (j : Json) : Bool :=
  a.kind == .land && strField j "region" == "Tokyo" &&
    (grantConflict year j ||
      ((!(boolField j "residential") || fieldsSupplied j) && !(commercial year j)))

def unknown (g : CanonGlobal) : List String :=
  let raw := arrField g.raw "assets"
  (g.assets.zipIdx.filter fun (a, i) => blocked g.year a (raw[i]?.getD Json.null)).map fun (_, i) =>
    s!"4100 Tokyo asset {i + 1}: recurrent land tax uncomputed; supplementary17(1)(1)-(4) and FY2026 remission section1 require consistent statutory classification; agricultural, other, missing or contradictory facts (incomplete)"

end JpGlobal.TokyoLandClass
