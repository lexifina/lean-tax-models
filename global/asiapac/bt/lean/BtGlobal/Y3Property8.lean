import TaxKernel.Global2
import BtGlobal.TransferDate

/-!
# BT 8: Property ownership transfer tax (land and buildings) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`. Spec: via owned transfer_scope_generator.py and unchanged original famgen.generate.
2025: Official MoF Property Ownership Transfer Tax Rules 2020, effective 16 January 2020, rules 5, 7, 15-17; held source, original quotes and conditions Existing ordinary buyer amounts retained; family and seller facts are not sufficient to establish exemption or absence of liability. Explicit property.assetKind or transfers[].assetKind outside land/buildings is uncomputed; a vehicle must not receive the land/building tariff. Source/condition map
2026: Official MoF Property Ownership Transfer Tax Rules 2020, effective 16 January 2020, rules 5, 7, 15-17; held source, original quotes and conditions Existing ordinary buyer amounts retained; family and seller facts are not sufficient to establish exemption or absence of liability. Renewable Energy Tax Exemption Act 2026 section 25 adds conditional relief from 15 May 2026; approved activity/entity, direction, concession and government-approval facts are not yet modelled. No blanket unchanged-law claim. Explicit property.assetKind or transfers[].assetKind outside land/buildings is uncomputed; a vehicle must not receive the land/building tariff. Source/condition map
Parameters:
* property ownership transfer tax, land: 3 (2025) -> 3 (2026); Rules on the Property Ownership Transfer Tax Act 2020, rule 5
* family exemption scope: None (2025) -> None (2026); Property Ownership Transfer Tax Rules 2020 rule 17
* seller payer scope: None (2025) -> None (2026); Property Ownership Transfer Tax Rules 2020 rules 15-16
This change reports unresolved family exemptions and seller liability; it does not compute the deed payer, vehicle transfers, or renewable-energy relief. National Bhutan rules, both year keys. No new rate or general confirmation flag. Explicit transfer/line dates must be real calendar dates; the absent-date whole-year convention is retained. No shared kernel change. Explicit property.assetKind or transfers[].assetKind outside land/buildings is uncomputed; a vehicle must not receive the land/building tariff. Source/condition map
An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
Generated guards restate the generator rules. Separate runtime statutory/diagnostic and old/new development checks are recorded
-/

namespace BtGlobal.Y3Property8
open TaxKernel TaxKernel.Global

def name : String := "4400 Property ownership transfer tax (land and buildings) (Y3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  []
def levies26 : List PropertyLevy :=
  []
def transfers25 : List TransferLevy :=
  [{ tax := "Property ownership transfer tax (land and buildings)", base := .priceOr [.assessedValue], conds := [.buyerType ["individual", "company", "nonResident", "other"]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Property Ownership Transfer Tax Act 2020 and its Rules rules 5, 7: 3 % of the sale value or the PAVA assessed value, whichever is higher (land and buildings)" },
   { tax := "Property ownership transfer tax (land and buildings)", conds := [.buyerType ["family"]], unpriced := some "family classification alone does not establish a Rule 17 exemption; specific relationship and transfer circumstances required; not computed", statute := "Property Ownership Transfer Tax Rules 2020 rule 17; 2025 and 2026" },
   { tax := "Property ownership transfer tax (land and buildings)", side := .seller, unpriced := some "seller role alone does not establish absence of liability; Rule 15 follows the payer in the sale deed and Rule 16 specifies buyers in particular transactions; payer and transaction facts required; not computed", statute := "Property Ownership Transfer Tax Rules 2020 rules 15-16; 2025 and 2026" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Property ownership transfer tax (land and buildings)", base := .priceOr [.assessedValue], conds := [.buyerType ["individual", "company", "nonResident", "other"]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Property Ownership Transfer Tax Act 2020 and its Rules rules 5, 7: 3 % of the sale value or the PAVA assessed value, whichever is higher (land and buildings)" },
   { tax := "Property ownership transfer tax (land and buildings)", conds := [.buyerType ["family"]], unpriced := some "family classification alone does not establish a Rule 17 exemption; specific relationship and transfer circumstances required; not computed", statute := "Property Ownership Transfer Tax Rules 2020 rule 17; 2025 and 2026" },
   { tax := "Property ownership transfer tax (land and buildings)", side := .seller, unpriced := some "seller role alone does not establish absence of liability; Rule 15 follows the payer in the sale deed and Rule 16 specifies buyers in particular transactions; payer and transaction facts required; not computed", statute := "Property Ownership Transfer Tax Rules 2020 rules 15-16; 2025 and 2026" }]

def family25 : Family := BtGlobal.TransferDate.family name levies25 transfers25
def notes25 (g : CanonGlobal) : List String := BtGlobal.TransferDate.familyNotes levies25 transfers25 g
def family26 : Family := BtGlobal.TransferDate.family name levies26 transfers26
def notes26 (g : CanonGlobal) : List String := BtGlobal.TransferDate.familyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"individual\"}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"family\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"individual\"}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"family\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BtGlobal.Y3Property8
