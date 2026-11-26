import ArGlobal.Pit

/-!
# Argentina: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `judgeAppointedYear`, `judicialSalary` | Ley 27.346 (B.O. 27-12-2016) art. 5: the salaries of national and provincial judges, magistrates and judicial officials are fourth-category income when the appointment took place from 2017 (LIG T.O. 2019 art. 82 a)); those appointed earlier keep the exemption of the former art. 20 p) |

A line without these keys gives the same output as before (`cover/WA/compat/AR.txt`).
-/

namespace ArGlobal.Cover
open TaxKernel TaxKernel.Global ArGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def adultsOf (c : Canon) : List Json := arr (c.raw.getObjValD "adults")

/-- The household with adult `i`'s wages lowered by `x` (Canon and raw line). -/
def lessWages (c : Canon) (i : Nat) (x : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (ad, k) => if k == i then { ad with wages := ad.wages - x } else ad),
           raw := match c.raw.getObjValD "adults" with
             | .arr xs => c.raw.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, k) =>
                 if k == i then aj.setObjVal! "wages" (toJson (intField aj "wages" - x)) else aj)).toArray)
             | _ => c.raw }

def exemptSalary (c : Canon) (i : Nat) : Int :=
  let a := (adultsOf c).getD i Json.null
  if !has a "judgeAppointedYear" || intField a "judgeAppointedYear" ≥ 2017 then 0 else
  min (pos (c.adults.getD i default).wages) (pos (intField a "judicialSalary" (c.adults.getD i default).wages))

def keyed (g : CanonGlobal) : Bool := (adultsOf g.household).any (has · "judgeAppointedYear")

def judgeF (pitOf : List String → Canon → Int) : Family :=
  { name := "1100 judicial salaries (optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      (List.range g.household.adults.length).filterMap fun i =>
        let x := exemptSalary g.household i
        if x == 0 then none else
        some (charge .pit "Impuesto a las ganancias: judicial salary exempt (appointed before 2017)" x id
          (fun _ => pitOf args (lessWages g.household i x) - pitOf args g.household) (event := s!"adult {i + 1}")
          (statute := "Ley 27.346 art. 5 (LIG T.O. 2019 art. 82 a)): judicial salaries taxed only for appointments from 2017; earlier appointees exempt (former art. 20 p)); stacked on the 1.x model")) }

def wrapModel (pitOf : List String → Canon → Int) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [judgeF pitOf],
           unsupported := fun a g => m.unsupported a g ++ (if keyed g then ["judicial salary: the whole of judicialSalary (default the adult's wages) read as the exempt remuneration"] else []) }

end ArGlobal.Cover
