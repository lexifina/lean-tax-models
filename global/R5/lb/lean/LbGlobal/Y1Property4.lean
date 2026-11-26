import TaxKernel.Global2

/-!
# LB 4: Built property tax (net rental income) (4100), generated (2026-11-23)

Kind `brackets_on_base`, input `property`. MoF Citizen Budget 2024 art. 51 (A/B).
2025: Bracket table read in the Ministry of Finance Citizen Budget 2024 (Article 51 of Budget Law 324 of 15.2.2024, built property tax on annual net income from built property, LBP): 4 % below 1.2 billion; 6 % from 1.2 to 2.4 billion; 8 % from 2.4 to 3.6 billion; 11 % from 3.6 to 6 billion (the document misprints "3.6 million"); 14 % above 6 billion. From the 2024 income an owner-occupied residential unit has a deduction of LBP 360 million from its annual net income. The tax is progressive by slice. PwC Lebanon (reviewed 1.7.2026) names no 2025 or 2026 change and the 2025 and 2026 Citizen Budget pamphlets show none, so the table holds for 2025 and 2026. The article text of the Budget Law itself was not read (the Constitutional Council annulled other articles on 9.4.2024; none of them is the built-property article as far as the Citizen Budget shows), hence B.
2026: Bracket table read in the Ministry of Finance Citizen Budget 2024 (Article 51 of Budget Law 324 of 15.2.2024, built property tax on annual net income from built property, LBP): 4 % below 1.2 billion; 6 % from 1.2 to 2.4 billion; 8 % from 2.4 to 3.6 billion; 11 % from 3.6 to 6 billion (the document misprints "3.6 million"); 14 % above 6 billion. From the 2024 income an owner-occupied residential unit has a deduction of LBP 360 million from its annual net income. The tax is progressive by slice. PwC Lebanon (reviewed 1.7.2026) names no 2025 or 2026 change and the 2025 and 2026 Citizen Budget pamphlets show none, so the table holds for 2025 and 2026. The article text of the Budget Law itself was not read (the Constitutional Council annulled other articles on 9.4.2024; none of them is the built-property article as far as the Citizen Budget shows), hence B.
Parameters:
* built property tax brackets on annual net rental income (LBP: [from, to, rate %], by slice): [[1200000000, '4'], [2400000000, '6'], [3600000000, '8'], [6000000000, '11'], [-1, '14']] (2025) -> [[1200000000, '4'], [2400000000, '6'], [3600000000, '8'], [6000000000, '11'], [-1, '14']] (2026); Budget Law 2024 (Law 324) art. 51, amending the built property tax law (Decree 144/1959)
* built property tax brackets on annual net rental income (LBP: [from, to, rate %], by slice): [[1200000000, '4'], [2400000000, '6'], [3600000000, '8'], [6000000000, '11'], [-1, '14']] (2025) -> [[1200000000, '4'], [2400000000, '6'], [3600000000, '8'], [6000000000, '11'], [-1, '14']] (2026); Budget Law 2024 (Law 324) art. 51, amending the built property tax law (Decree 144/1959)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace LbGlobal.Y1Property4
open TaxKernel TaxKernel.Global

def name : String := "4100 Built property tax (net rental income) (Y1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "Built property tax (net rental income)", base := .rentalValue, exempt := 360000000, conds := [.ownerOccupied true], rate := { bands := [{ upTo := 1200000000, rateNum := 4 }, { upTo := 2400000000, rateNum := 6 }, { upTo := 3600000000, rateNum := 8 }, { upTo := 6000000000, rateNum := 11 }, { rateNum := 14 }], rateDen := 100 }, statute := "Law 282 of 17.4.2020 amending the built property tax (Citizen Budget 2024 art. 51): 4 / 6 / 8 / 11 / 14 % by slice of the annual net rental income (LBP 1.2 / 2.4 / 3.6 / 6 bn); owner-occupied residential unit: deduction of LBP 360 m from the net income" },
   { tax := "Built property tax (net rental income)", base := .rentalValue, conds := [.ownerOccupied false], rate := { bands := [{ upTo := 1200000000, rateNum := 4 }, { upTo := 2400000000, rateNum := 6 }, { upTo := 3600000000, rateNum := 8 }, { upTo := 6000000000, rateNum := 11 }, { rateNum := 14 }], rateDen := 100 }, statute := "Law 282 of 17.4.2020 amending the built property tax (Citizen Budget 2024 art. 51): 4 / 6 / 8 / 11 / 14 % by slice of the annual net rental income (LBP 1.2 / 2.4 / 3.6 / 6 bn)" }]
def levies26 : List PropertyLevy :=
  [{ tax := "Built property tax (net rental income)", base := .rentalValue, exempt := 360000000, conds := [.ownerOccupied true], rate := { bands := [{ upTo := 1200000000, rateNum := 4 }, { upTo := 2400000000, rateNum := 6 }, { upTo := 3600000000, rateNum := 8 }, { upTo := 6000000000, rateNum := 11 }, { rateNum := 14 }], rateDen := 100 }, statute := "Law 282 of 17.4.2020 amending the built property tax (Citizen Budget 2024 art. 51): 4 / 6 / 8 / 11 / 14 % by slice of the annual net rental income (LBP 1.2 / 2.4 / 3.6 / 6 bn); owner-occupied residential unit: deduction of LBP 360 m from the net income" },
   { tax := "Built property tax (net rental income)", base := .rentalValue, conds := [.ownerOccupied false], rate := { bands := [{ upTo := 1200000000, rateNum := 4 }, { upTo := 2400000000, rateNum := 6 }, { upTo := 3600000000, rateNum := 8 }, { upTo := 6000000000, rateNum := 11 }, { rateNum := 14 }], rateDen := 100 }, statute := "Law 282 of 17.4.2020 amending the built property tax (Citizen Budget 2024 art. 51): 4 / 6 / 8 / 11 / 14 % by slice of the annual net rental income (LBP 1.2 / 2.4 / 3.6 / 6 bn)" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":true}}") == [0]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":false}}") == [40000]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":true}}") == [0]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":false}}") == [40000]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end LbGlobal.Y1Property4
