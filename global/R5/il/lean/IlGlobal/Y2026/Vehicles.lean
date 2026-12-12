import IlGlobal.Vehicles

/-! # Israel 2026: vehicle licence fee (5200) (builder B1, reviewer R1 row il 8)

Transport Regulations 1961, First Schedule part ג, amounts from 1 April 2026 (KT 12353; research il 8, params A):
group 1 1 266 / 1 109 / 972 / 849 ... group 7 5 364 / 3 753 / 2 627 / 1 840; motorcycles 52 / 194 / 357, electric 52;
Appendix א table 1כ (cars first registered in 2026): 117 000 / 141 000 / 167 000 / 188 000 / 244 000 / 347 000.
January-March 2026 keep the amounts from 1 April 2025 (KT 11753, the 2025 model's `fee2025`). As in 2025 the renewal is
taken in the month of first registration, else 3/12 + 9/12 of the two; age = 2026 − firstRegYear. The s. 84
broadcasting addition for 2026 was not read: not charged, listed grade C (R1: entry B). -/

namespace IlGlobal.Y2026.Vehicles
open TaxKernel TaxKernel.Global IlGlobal

def groupBounds26 (y : Nat) : Option (List Int) :=
  if y = 2026 then some [117000, 141000, 167000, 188000, 244000, 347000] else IlGlobal.groupBounds y

def fee2026 : List (List Int) :=
  [[1266, 1109, 972, 849], [1610, 1404, 1230, 1076], [1941, 1698, 1487, 1297], [2315, 1968, 1674, 1422],
   [2651, 2184, 1802, 1490], [3764, 2823, 2117, 1585], [5364, 3753, 2627, 1840]]

def windowNote26 (m : Nat) : String :=
  if m = 0 then "KT 11753 (from 1/4/2025) × 3/12 + KT 12353 (from 1/4/2026) × 9/12 (no renewal month)"
  else if m ≤ 3 then s!"KT 11753 (amounts from 1/4/2025; renewal month {m})" else s!"KT 12353 (amounts from 1/4/2026; renewal month {m})"

def carFee26 (y : Nat) (price : Int) (m : Nat := 0) : Option Int :=
  (groupBounds26 y).map fun bs =>
    let g := priceGroup bs price
    let c := ageCol (2026 - (y : Int))
    window m (cell fee2025 g c) (cell fee2026 g c)

def motoFee26 (v : Vehicle) : Option Int :=
  let m := v.firstRegMonth
  if v.fuel == .electric then some (window m 51 52)
  else if v.engineCcm < 0 then none
  else if v.engineCcm ≤ 50 then some (window m 51 52)
  else if v.engineCcm ≤ 150 then some (window m 189 194)
  else some (window m 348 357)

def carFeeOf26 (v : Vehicle) : Option Int := if v.listPrice ≥ 0 then carFee26 v.firstRegYear v.listPrice v.firstRegMonth else none

def vehicleCharges26 (v : Vehicle) (k : Nat) : List Charge :=
  let ev := s!"vehicle {k + 1} ({v.source})"
  if v.kind == "car" then
    match carFeeOf26 v with
    | some f =>
      let grp := priceGroup ((groupBounds26 v.firstRegYear).getD []) v.listPrice
      [charge .useOfGoods "אגרת רישיון רכב (licence fee, private car)" v.listPrice pos (fun _ => f) (event := ev)
         (statute := s!"Transport Regulations First Schedule part ג item 2(א), Appendix א (price group {grp}); {windowNote26 v.firstRegMonth}"),
       charge .useOfGoods "תוספת אגרה לתאגיד השידור (licence fee addition, s. 84)" v.listPrice pos (fun _ => 139) (event := ev)
         (statute := "Transport Ordinance s. 84; KT 11753 from 1 April 2025, NIS 139; carried forward, 2026 unverified") ]
    | none => []
  else if v.kind == "motorcycle" then
    match motoFee26 v with
    | some f => [charge .useOfGoods "אגרת רישיון אופנוע (licence fee, motorcycle)" (max v.engineCcm 0) pos (fun _ => f) (event := ev)
         (statute := s!"Transport Regulations First Schedule part ג item 5 (by cm³; electric 5(ב)); {windowNote26 v.firstRegMonth}")]
    | none => []
  else []

def vehicles26 : Family :=
  { IlGlobal.vehicles with run := fun _ g _ => g.vehicles.zipIdx.flatMap fun (v, k) => vehicleCharges26 v k }

def families : List Family := [vehicles26]

def unsupported26 (g : CanonGlobal) : List String :=
  (g.vehicles.zipIdx.filterMap fun (v, k) =>
    if v.kind == "car" then
      if (carFeeOf26 v).isSome then none
      else some s!"5200 licence fee: vehicle {k + 1} ({v.source}): needs listPrice and a first registration 2017-2026 (older price-group tables not read) (grade C)"
    else if v.kind == "motorcycle" then
      if (motoFee26 v).isSome then none else some s!"5200 licence fee: vehicle {k + 1} ({v.source}): motorcycle engineCcm not given (grade C)"
    else some s!"5200 licence fee: vehicle {k + 1} ({v.source}, {v.kind}): commercial and other vehicle fees not modelled (grade C)")
  ++ (if g.vehicles.isEmpty then [] else
      ["licence fee 2026: renewal taken in the month of first registration (firstRegMonth: January-March April-2025 amounts, else April-2026); without it 3/12 + 9/12 of the two; age = 2026 − firstRegYear",
       "5200 תוספת אגרה לתאגיד השידור (licence fee addition, s. 84): carried forward, 2026 unverified (NIS 139)"])

-- group 1, age ≤ 3, renewal in June: 1 266 (2025: 1 233); in February: the April 2025 amount 1 233
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard carFee26 2024 100000 6 == some 1266
#guard IlGlobal.carFee 2024 100000 6 == some 1233
#guard carFee26 2024 100000 2 == some 1233
-- no month: (3 × 1 233 + 9 × 1 266) / 12 = 1 257.75 -> 1 257
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard carFee26 2024 100000 == some 1257
-- 2026 registration, price 116 000: group 1 (limit 117 000); 118 000: group 2 (2026 table 1כ) -> 1 610 in June
#guard carFee26 2026 116000 6 == some 1266
#guard carFee26 2026 118000 6 == some 1610
#guard IlGlobal.carFee 2026 116000 6 == none
-- age column moves: a 2022 car is 4 years old in 2026 (column 2): group 1 June 1 109
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard carFee26 2022 100000 6 == some 1109
-- motorcycles: 151 cm³ June 357 (2025: 348)
#guard motoFee26 { kind := "motorcycle", engineCcm := 200, firstRegMonth := 6 } == some 357
#guard IlGlobal.motoFee { kind := "motorcycle", engineCcm := 200, firstRegMonth := 6 } == some 348

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((vehicleCharges26 { kind := "car", firstRegYear := 2026, listPrice := 116000, firstRegMonth := 6 } 0).map (·.due)) == [1266, 139]

end IlGlobal.Y2026.Vehicles
