import TaxKernel.Global
import TaxKernel.Global2.Vehicle
import TaxKernel.Global2.Basket

/-!
# TaxKernel.Global2.InputVocab (L057, reviewer D10 2026-12-12)

A model that reads an input text into a closed type of its own (a place, a kind, a sub-category: a declared
constructor per accepted form and an `other` constructor keeping the raw text) must say when a line's value is
`other`: no rule of that type meets it, and before this module the line went on silently. A model names those values
in `GlobalModel.inputNotes`; the kernel prints them under `"assumedInputs"` (`OutGlobal.toJson`; the loop's
`LineGuard.withAssumedInputs` keeps them next to its own notes).

* `vocabNote path what t declared`: the note for one value (`none` when it is declared or empty).
* `regionNotes what declared g`: every `region` of the line (assets, purchases, the company, the company's vehicles)
  that the model's place reader does not declare.
* `subNotesOf what declared g`: every consumption line whose `"sub"` (`SpendX.sub`) the model's sub-category reader
  does not declare.
-/
open Lean

namespace TaxKernel.Global

/-- The `"assumedInputs"` note for the text `t` at `path` read into the vocabulary `what`: `none` when `declared` (or
the text is empty: the field not given, which each reader declares as its own `unstated` / default). -/
def vocabNote (path what t : String) (declared : Bool) : Option String :=
  if declared || t.isEmpty then none
  else some s!"{path} \"{t}\" is not in {what}: no rule of the model by that value meets it"

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **An undeclared, non-empty value is always reported.** -/
theorem vocabNote_reported (path what t : String) (h : t.isEmpty = false) :
    (vocabNote path what t false).isSome = true := by
  simp [vocabNote, h]

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- A declared value gives no note. -/
theorem vocabNote_declared (path what t : String) : vocabNote path what t true = none := by
  simp [vocabNote]

/-- The `region` texts of the line, each with its input path: assets, purchases, the company, the company's
vehicles (`CanonGlobal.vehicles`, origin `companyVehicle`). -/
def lineRegions (g : CanonGlobal) : List (String × String) :=
  (g.assets.zipIdx.map fun (a, i) => (s!"assets[{i}].region", a.region))
  ++ (g.purchases.zipIdx.map fun (p, i) => (s!"purchases[{i}].region", p.region))
  ++ [("company.region", g.company.region)]
  ++ (g.vehicles.filterMap fun v => match v.origin with
      | .companyVehicle k => some (s!"company.vehicles[{k - 1}].region", v.region)
      | _ => none)

/-- The notes for every region of the line that the model's place reader (`declared`) does not declare. -/
def regionNotes (what : String) (declared : String → Bool) (g : CanonGlobal) : List String :=
  (lineRegions g).filterMap fun (p, r) => vocabNote p what r (declared r)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **Every undeclared region of the line is reported**: a non-empty region the reader does not declare, at any of
the line's region paths, has its note in `regionNotes`. -/
theorem regionNotes_reported (what : String) (declared : String → Bool) (g : CanonGlobal) (p r : String)
    (hm : (p, r) ∈ lineRegions g) (hd : declared r = false) (he : r.isEmpty = false) :
    vocabNote p what r false ∈ (regionNotes what declared g).map some := by
  unfold regionNotes
  have hs : (vocabNote p what r false).isSome = true := vocabNote_reported p what r he
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn]
  apply List.mem_map_of_mem
  apply List.mem_filterMap.mpr
  exact ⟨(p, r), hm, by simp only [hd]; exact hn⟩

/-- The notes for every consumption line whose `sub` (as `consumptionX` reads it) the model's sub-category reader
(`declared`) does not declare. -/
def subNotesOf (what : String) (declared : String → Bool) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((_, x), i) => vocabNote s!"consumption[{i}].sub" what x.sub (declared x.sub)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **Every undeclared sub-category of a consumption line is reported.** -/
theorem subNotesOf_reported (what : String) (declared : String → Bool) (g : CanonGlobal) (i : Nat) (s : Spend) (x : SpendX)
    (hm : ((s, x), i) ∈ (consumptionX g).zipIdx) (hd : declared x.sub = false) (he : x.sub.isEmpty = false) :
    vocabNote s!"consumption[{i}].sub" what x.sub false ∈ (subNotesOf what declared g).map some := by
  unfold subNotesOf
  have hs : (vocabNote s!"consumption[{i}].sub" what x.sub false).isSome = true := vocabNote_reported _ what x.sub he
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn]
  apply List.mem_map_of_mem
  apply List.mem_filterMap.mpr
  exact ⟨((s, x), i), hm, by simp only [hd]; exact hn⟩

/-- A toy line: a BC home, a Yukon home and a purchase without a region. -/
private def toyLine : CanonGlobal :=
  let a1 : Asset := { kind := .home, value := 1, region := "BC" }
  let a2 : Asset := { kind := .home, value := 1, region := "Yukon" }
  let p1 : Purchase := { kind := .home, price := 1 }
  { (default : CanonGlobal) with assets := [a1, a2], purchases := [p1] }

-- provenance: regression (the reader on a declared and an undeclared region)
#guard regionNotes "the toy places (BC)" (fun r => r == "BC") toyLine ==
  ["assets[1].region \"Yukon\" is not in the toy places (BC): no rule of the model by that value meets it"]

/-- A toy model whose place reader declares BC only. -/
private def toyModel : GlobalModel :=
  { code := "XX", currency := "XXX", pit := fun _ _ => Json.null,
    inputNotes := regionNotes "the toy places (BC)" (fun r => r == "BC") }

-- provenance: regression (end to end: the model's note is printed, and the loop keeps it next to its own notes)
#guard ((toyModel.computeGlobal [] toyLine).toJson.getObjVal? "assumedInputs").toOption ==
  some (Json.arr #[Json.str "assets[1].region \"Yukon\" is not in the toy places (BC): no rule of the model by that value meets it"])
#guard ((toyModel.computeGlobal [] { toyLine with assets := [] }).toJson.getObjVal? "assumedInputs").toOption == none
#guard printedAssumed ((Json.parse (withAssumedInputs "{\"id\":\"a\"}"
    (Json.compress (toyModel.computeGlobal [] toyLine).toJson))).toOption.getD Json.null) ==
  ["year absent (no \"year\", no household \"year\", no \"date\"): read as 2025 unless --date is given",
   "assets[1].region \"Yukon\" is not in the toy places (BC): no rule of the model by that value meets it"]

/-- A toy line: three consumption lines, `sub` "beer", "craftX" and none. -/
private def toySubLine : CanonGlobal :=
  let c1 : Spend := { good := .beer, amount := 1 }
  let c3 : Spend := { good := .wine, amount := 1 }
  let raw := (Json.parse "{\"consumption\":[{\"good\":\"beer\",\"amount\":1,\"sub\":\"beer\"},{\"good\":\"beer\",\"amount\":1,\"sub\":\"craftX\"},{\"good\":\"wine\",\"amount\":1}]}").toOption.getD Json.null
  { (default : CanonGlobal) with consumption := [c1, c1, c3], raw := raw }

-- provenance: regression (a consumption line with an undeclared sub is reported; a declared or empty one is not)
#guard subNotesOf "the toy subs (beer)" (fun t => t == "beer") toySubLine ==
  ["consumption[1].sub \"craftX\" is not in the toy subs (beer): no rule of the model by that value meets it"]

end TaxKernel.Global
