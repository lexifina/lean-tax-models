import AuGlobal.Place
import AuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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
Without a final assessment, the legacy profile represents ordinary taxable
investment land. Optional asset nswSurchargeAssessmentConfirmed=true with an
integer nswSurchargeTaxableValue supplies the final surcharge-taxable interest
after s.5A(4) ownership/apportionment and all applicable exclusions, including
s.5B where established. Zero represents a fully excluded interest. The final
value must be between zero and the supplied statutory asset value. These facts
do not change ordinary land tax or independently decide residence, trust, mixed
use, developer or other special eligibility.
Other years, asset kinds, regions and absent/false declarations are unchanged.
The existing whole-dollar output convention floors the computed charge.
-/

namespace AuGlobal.ResidentialLand
open TaxKernel TaxKernel.Global

def charges (g : CanonGlobal) : List Charge :=
  -- Section 5A(2)(d): taxing dates from31December2024, including31December2025 for2026.
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«entity».str g.raw != "household" then [] else
  let raw := TaxKernel.K.«assets».arr g.raw
  let values := g.assets.zipIdx.filterMap fun (a, i) =>
    let j := raw[i]?.getD Lean.Json.null
    if a.kind == .land && AuGlobal.AuPlace.ofText a.region == AuGlobal.AuPlace.nsw && TaxKernel.K.«residential».bool j &&
        TaxKernel.K.«foreignOwner».bool j then
      let assessed := (j.getObjValAs? Int "nswSurchargeTaxableValue").toOption
      let value := match assessed with
        | some v => if TaxKernel.K.«nswSurchargeAssessmentConfirmed».bool j &&
            v >= 0 && v <= pos a.statutoryValue then v else pos a.statutoryValue
        | none => pos a.statutoryValue
      some value
    else none
  let finalAssessment := (g.assets.zipIdx).any fun (a, i) =>
    let j := raw[i]?.getD Lean.Json.null
    a.kind == .land && AuGlobal.AuPlace.ofText a.region == AuGlobal.AuPlace.nsw && TaxKernel.K.«residential».bool j &&
    TaxKernel.K.«foreignOwner».bool j && TaxKernel.K.«nswSurchargeAssessmentConfirmed».bool j &&
    (match (j.getObjValAs? Int "nswSurchargeTaxableValue").toOption with
     | some v => v >= 0 && v <= pos a.statutoryValue
     | none => false)
  let v := isum values
  if v <= 0 then [] else
  [charge .propertyRecurrent "Surcharge land tax (NSW)" v id
    (fun base => divR .down (500 * base) BP) (level := .state)
    (statute := "Land Tax Act 1956 (NSW) s.5A(1),(2)(d),(3),(4)(a)-(h); 2025 taxable residential ownership share; statutory text in Heilmann [2026] NSWCATAD180 https://www.caselaw.nsw.gov.au/decision/19ec8b5129b3a2440423bda1" ++ (if g.year == 2026 then "; 2026: s.5A(2)(d), residential land owned at midnight31December in any other year commencing2024, at5percent; statutory text re-read 26 November 2026 on officialNSWCaselaw; no general/premium threshold under s.5A(3)" else "") ++ (if finalAssessment then "; final certified surcharge-taxable interest supplied after s.5A(4) ownership, apportionment and applicable exclusions; eligibility classification not recomputed" else ""))]

end AuGlobal.ResidentialLand

