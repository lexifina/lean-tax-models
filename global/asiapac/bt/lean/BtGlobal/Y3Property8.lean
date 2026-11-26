import TaxKernel.Global2

/-!
# BT 8: Property ownership transfer tax (land and buildings) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`. (2026-11-23): Rules on the Property Ownership Transfer Tax Act 2020, rules 5-9, 15-17.
2025: RW2: Rules on the Property Ownership Transfer Tax Act 2020, rules 5-9: land transfer tax 3 % of the sale value or the PAVA assessed value, whichever is higher; building 3 % of the sale value or assessed value (rental-value method, capitalisation 12.5 freehold) whichever is higher; vehicles 1 %. Rule 15: payable by the person specified in the sale deed; rule 16: buyer at auctions and from diplomatic bodies on the minimum reserve price; rule 17: exempt between spouse, parents and children, grandparents to grandchildren, siblings (inheritance), divorce settlement, religious bodies, and others. R18 screen of the DRC list 1.6.2025-19.11.2026: the Act and Rules not amended, so the same in 2025 and 2026. for the rule text (read), B for no change. The Property Tax Act 2022 (in force 1.1.2023) adds only annual land tax and building tax of 0.1 % of taxable value (4100).
2026: RW2: Rules on the Property Ownership Transfer Tax Act 2020, rules 5-9: land transfer tax 3 % of the sale value or the PAVA assessed value, whichever is higher; building 3 % of the sale value or assessed value (rental-value method, capitalisation 12.5 freehold) whichever is higher; vehicles 1 %. Rule 15: payable by the person specified in the sale deed; rule 16: buyer at auctions and from diplomatic bodies on the minimum reserve price; rule 17: exempt between spouse, parents and children, grandparents to grandchildren, siblings (inheritance), divorce settlement, religious bodies, and others. R18 screen of the DRC list 1.6.2025-19.11.2026: the Act and Rules not amended, so the same in 2025 and 2026. for the rule text (read), B for no change. The Property Tax Act 2022 (in force 1.1.2023) adds only annual land tax and building tax of 0.1 % of taxable value (4100).
Parameters:
* property ownership transfer tax, land: 3 (2025) -> 3 (2026); Rules on the Property Ownership Transfer Tax Act 2020, rule 5

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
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
  [{ tax := "Property ownership transfer tax (land and buildings)", base := .priceOr [.assessedValue], conds := [.buyerType ["individual", "company", "nonResident", "other"]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Property Ownership Transfer Tax Act 2020 and its Rules rules 5, 7: 3 % of the sale value or the PAVA assessed value, whichever is higher (land and buildings)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Property ownership transfer tax (land and buildings)", base := .priceOr [.assessedValue], conds := [.buyerType ["individual", "company", "nonResident", "other"]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Property Ownership Transfer Tax Act 2020 and its Rules rules 5, 7: 3 % of the sale value or the PAVA assessed value, whichever is higher (land and buildings)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"individual\"}]}}") == [30000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"individual\"}]}}") == [30000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BtGlobal.Y3Property8
