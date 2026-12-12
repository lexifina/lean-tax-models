import TaxKernel.Global2

/-!
# IS 2: Vörugjald, olíugjald og kolefnisgjald á eldsneyti (5121), 2025 and 2026 (grade A)

Primary statutory sources (official Lagasafn XMLs in `is/law/`, SHA-256 in `is/law/SHA256SUMS`):
* Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl.:
  - 2025 (`is/law/156b_1993_29.xml`, as amended by L. 127/2024, 51.-52. gr.):
    14. gr.: "Greiða skal 34,55 kr. vörugjald af hverjum lítra af bensíni."
    15. gr. 1. mgr.: "Af blýlausu bensíni skal greiða 55,65 kr. af hverjum lítra..."
  - 2026 (`is/law/158a_1993_29.xml`): 14. og 15. gr. repealed from 2026-01-01 (replaced by universal kílómetragjald).
* Lög nr. 87/2004 um olíugjald og kílómetragjald:
  - 2025 (`is/law/156b_2004_87.xml`, as amended by L. 127/2024, 53. gr.):
    1. gr. 4. mgr.: "Fjárhæð olíugjalds skal vera 77,30 kr. á hvern lítra af olíu." (non-fossil biofuel share exempt: not modelled).
  - 2026 (`is/law/158a_2004_87.xml`): "Felld úr gildi skv. l. 100/2025, 28. gr." (abolished from 2026-01-01).
* Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald):
  - 2025 (`is/law/156b_2009_129.xml`, as amended by L. 127/2024, 49. gr.):
    1. gr. 3. mgr.: "Fjárhæð kolefnisgjalds skal vera 21,40 kr. á hvern lítra af gas- og dísilolíu, 18,60 kr. á hvern lítra af bensíni..."
  - 2026 (`is/law/158a_2009_129.xml`, as amended by L. 100/2025, 29. gr., effective 2026-01-01):
    1. gr. 3. mgr.: "Fjárhæð kolefnisgjalds skal vera 28,30 kr. á hvern lítra af gas- og dísilolíu, 24,25 kr. á hvern lítra af bensíni..."
-/

namespace IsGlobal.F1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Vörugjald og kolefnisgjald á eldsneyti (reviewer F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .petrol, name := "Almennt vörugjald af bensíni", perUnitNum := 691, perUnitDen := 20,
     statute := "Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl. 14. gr. (L. 127/2024 51. gr., Lagasafn 156b): 34,55 kr./l" },
   { good := .petrol, name := "Sérstakt vörugjald af bensíni", perUnitNum := 1113, perUnitDen := 20,
     statute := "Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl. 15. gr. 1. mgr. (L. 127/2024 52. gr., Lagasafn 156b): 55,65 kr./l (blýlaust bensín)" },
   { good := .diesel, name := "Olíugjald", perUnitNum := 773, perUnitDen := 10,
     statute := "Lög nr. 87/2004 um olíugjald og kílómetragjald 1. gr. 4. mgr. (L. 127/2024 53. gr., Lagasafn 156b): 77,30 kr./l" },
   { good := .petrol, name := "Kolefnisgjald", perUnitNum := 93, perUnitDen := 5,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 127/2024 49. gr., Lagasafn 156b): bensín 18,60 kr./l" },
   { good := .diesel, name := "Kolefnisgjald", perUnitNum := 107, perUnitDen := 5,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 127/2024 49. gr., Lagasafn 156b): gas- og dísilolía 21,40 kr./l" },
   { good := .heatingOil, name := "Kolefnisgjald", perUnitNum := 107, perUnitDen := 5,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 127/2024 49. gr., Lagasafn 156b): gas- og dísilolía 21,40 kr./l" }]

def rules26 : List ExciseRule :=
  [{ good := .petrol, name := "Kolefnisgjald", perUnitNum := 97, perUnitDen := 4,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 100/2025 29. gr., Lagasafn 158a): bensín 24,25 kr./l" },
   { good := .diesel, name := "Kolefnisgjald", perUnitNum := 283, perUnitDen := 10,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 100/2025 29. gr., Lagasafn 158a): gas- og dísilolía 28,30 kr./l" },
   { good := .heatingOil, name := "Kolefnisgjald", perUnitNum := 283, perUnitDen := 10,
     statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta 1. gr. 3. mgr. (L. 100/2025 29. gr., Lagasafn 158a): gas- og dísilolía 28,30 kr./l" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["5121 tóbaksgjald (Lög nr. 96/1995 9.-10. gr.) not modelled"]
   else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [345, 556, 186]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [773, 214]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"heatingOil\",\"amount\":100000,\"quantity\":10000}]}") == [214]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [242]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [283]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"heatingOil\",\"amount\":100000,\"quantity\":10000}]}") == [283]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end IsGlobal.F1Excise2
