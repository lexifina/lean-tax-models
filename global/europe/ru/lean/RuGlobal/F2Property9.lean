import TaxKernel.Global2

/-!
# RU 9: Государственная пошлина за регистрацию перехода права собственности (4400), generated (2026-11-23)

Kind `brackets_on_base`, input `property`. (/R22).
2025: Russia levies no real-estate transfer tax; the state duty for registering a transfer of ownership (НК ст. 333.33 п. 1 пп. 22) is the 4400 charge. Its rates were restated by 275-ФЗ of 31.07.2025 and applied from 1.1.2025 (ст. 2 п. 4), so 2025 and 2026 have one schedule: individuals 4 000 RUB when the cadastral value of the object (or of the share) is not more than 20 m RUB or not determined; above 20 m RUB, 0,02 % of the cadastral value, at least 0,02 % of the deal price and at most 500 000 RUB, rounded down to whole 100 RUB. No later law amends пп. 22: of the 45 laws of 1.1.2025-22.11.2026 naming the НК, those naming ст. 333.33 (179-ФЗ: пп. 59-61, 66; 142-ФЗ: пп. 105; 187-ФЗ: пп. 146) and the general part-two laws (425-ФЗ item 81, 271-ФЗ, 190-ФЗ) touch other sub-items; the current legalacts.ru text matches 275-ФЗ. Inputs: transfers[].price, property.cadastralValue (buyer pays; organisations 44 000 RUB / 0,2 % above 22 m RUB, max 1 m RUB).
2026: Russia levies no real-estate transfer tax; the state duty for registering a transfer of ownership (НК ст. 333.33 п. 1 пп. 22) is the 4400 charge. Its rates were restated by 275-ФЗ of 31.07.2025 and applied from 1.1.2025 (ст. 2 п. 4), so 2025 and 2026 have one schedule: individuals 4 000 RUB when the cadastral value of the object (or of the share) is not more than 20 m RUB or not determined; above 20 m RUB, 0,02 % of the cadastral value, at least 0,02 % of the deal price and at most 500 000 RUB, rounded down to whole 100 RUB. No later law amends пп. 22: of the 45 laws of 1.1.2025-22.11.2026 naming the НК, those naming ст. 333.33 (179-ФЗ: пп. 59-61, 66; 142-ФЗ: пп. 105; 187-ФЗ: пп. 146) and the general part-two laws (425-ФЗ item 81, 271-ФЗ, 190-ФЗ) touch other sub-items; the current legalacts.ru text matches 275-ФЗ. Inputs: transfers[].price, property.cadastralValue (buyer pays; organisations 44 000 RUB / 0,2 % above 22 m RUB, max 1 m RUB).
Parameters:
* state duty on registration of ownership, individuals (cadastral value up to 20 m RUB or not determined): {'bands': [[-1, '0', 4000]], 'whole': True} (2025) -> {'bands': [[-1, '0', 4000]], 'whole': True} (2026); НК ст. 333.33 п. 1 пп. 22 abz. 3
* state duty on registration of ownership, individuals (cadastral value above 20 m RUB): [[2500000000, '0.02'], [-1, '0']] (2025) -> [[2500000000, '0.02'], [-1, '0']] (2026); НК ст. 333.33 п. 1 пп. 22 abz. 4 and last abz.

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace RuGlobal.F2Property9
open TaxKernel TaxKernel.Global

def name : String := "4400 Государственная пошлина за регистрацию перехода права собственности (F2)"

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
  [{ tax := "Государственная пошлина (регистрация права собственности)", conds := [.prop (.atMost .cadastralValue 20000000)], entity := some .household, rate := { bands := [{ fixed := 4000 }], rateDen := 1, whole := true }, statute := "НК РФ ст. 333.33 п. 1 пп. 22 (as restated by 275-ФЗ of 31.07.2025, from 1.1.2025) abz. 3: RUB 4,000 (cadastral value up to RUB 20 m)" },
   { tax := "Государственная пошлина (регистрация права собственности)", base := .priceOr [.cadastralValue], conds := [.prop (.above .cadastralValue 20000000)], entity := some .household, rate := { bands := [{ upTo := 2500000000, rateNum := 1 }, {}], rateDen := 5000 }, statute := "НК РФ ст. 333.33 п. 1 пп. 22 (as restated by 275-ФЗ of 31.07.2025, from 1.1.2025) abz. 4: 0.02 % of the cadastral value, at least 0.02 % of the price (the higher of both), at most RUB 500,000" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Государственная пошлина (регистрация права собственности)", conds := [.prop (.atMost .cadastralValue 20000000)], entity := some .household, rate := { bands := [{ fixed := 4000 }], rateDen := 1, whole := true }, statute := "НК РФ ст. 333.33 п. 1 пп. 22 (as restated by 275-ФЗ of 31.07.2025, from 1.1.2025) abz. 3: RUB 4,000 (cadastral value up to RUB 20 m)" },
   { tax := "Государственная пошлина (регистрация права собственности)", base := .priceOr [.cadastralValue], conds := [.prop (.above .cadastralValue 20000000)], entity := some .household, rate := { bands := [{ upTo := 2500000000, rateNum := 1 }, {}], rateDen := 5000 }, statute := "НК РФ ст. 333.33 п. 1 пп. 22 (as restated by 275-ФЗ of 31.07.2025, from 1.1.2025) abz. 4: 0.02 % of the cadastral value, at least 0.02 % of the price (the higher of both), at most RUB 500,000" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"cadastralValue\":20000000,\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [4000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"cadastralValue\":20000001,\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [4000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"cadastralValue\":20000000,\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [4000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"cadastralValue\":20000001,\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [4000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end RuGlobal.F2Property9
