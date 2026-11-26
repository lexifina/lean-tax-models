import AuGlobal.Pit
import TaxKernel.Global2

/-!
# NSW 2025 and 2026: surcharge on explicitly declared foreign-owned residential land

Land Tax Act 1956 (NSW) s.5A(1), (2)(d), (3), (4)(a)-(h), reproduced verbatim
as the provision applicable to the 2025 assessment in Heilmann v Chief
Commissioner of State Revenue [2026] NSWCATAD 180, official NSW Caselaw:
https://www.caselaw.nsw.gov.au/decision/19ec8b5129b3a2440423bda1
The text charges 5% for the year following 31 December 2024 and later taxing
dates, in addition to ordinary land tax and without its threshold.

This addition covers the registered 2025 and 2026 household interface: kind land,
region NSW, residential=true and foreignOwner=true. The latter asserts statutory
foreign-owner status; the statutory asset value is the taxable residential value
of that owner's interest at the taxing date, already apportioned where needed.
The parcel is ordinary investment land, without a s.5B residence exemption or
the trustee/special exceptions in s.5A(4). Residence, trust, ownership-share and
mixed-use eligibility are not inferred from nationality or market value.
Other years, asset kinds, regions and absent/false declarations are unchanged.
The existing whole-dollar output convention floors the computed charge.
-/

namespace AuGlobal.ResidentialLand
open TaxKernel TaxKernel.Global

def charges (g : CanonGlobal) : List Charge :=
  -- Section 5A(2)(d): taxing dates from31December2024, including31December2025 for2026.
  if (g.year != 2025 && g.year != 2026) || strField g.raw "entity" != "household" then [] else
  let raw := arrField g.raw "assets"
  let values := g.assets.zipIdx.filterMap fun (a, i) =>
    let j := raw[i]?.getD Lean.Json.null
    if a.kind == .land && a.region == "NSW" && boolField j "residential" &&
        boolField j "foreignOwner" then some (pos a.statutoryValue) else none
  let v := isum values
  if v <= 0 then [] else
  [charge .propertyRecurrent "Surcharge land tax (NSW)" v id
    (fun base => divR .down (500 * base) BP) (level := .state)
    (statute := "Land Tax Act 1956 (NSW) s.5A(1),(2)(d),(3),(4)(a)-(h); 2025 taxable residential ownership share; statutory text in Heilmann [2026] NSWCATAD180 https://www.caselaw.nsw.gov.au/decision/19ec8b5129b3a2440423bda1" ++ (if g.year == 2026 then "; 2026: s.5A(2)(d), residential land owned at midnight31December in any other year commencing2024, at5percent; statutory text re-read 26 November 2026 on officialNSWCaselaw; no general/premium threshold under s.5A(3)" else ""))]

end AuGlobal.ResidentialLand

