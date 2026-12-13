-- installed from cover/shared/lean/ComponentProjection.lean by install_shared.py; edit the source, not this copy
import TaxKernel.Global

/-! Component-specific input views above the existing model and its wrappers.
Each group starts from the original input. Views within one group compose once.
Views and component selectors are installed country code, never JSON overrides. -/
namespace ComponentProjection
open TaxKernel TaxKernel.Global Lean

structure Component where
  oecd : Oecd
  bearer : Bearer
  level : Level
  /-- L057 (reviewer D18): the typed charge id the component is limited to (`none`: every charge of the oecd/bearer/level);
  read through `Charge.isId`, never through the printed `tax` label -/
  chargeId : Option ChargeId := none
  deriving BEq

def Component.matches (s : Component) (c : Charge) : Bool :=
  s.oecd == c.oecd && s.bearer == c.bearer && s.level == c.level && s.chargeId.all c.isId

def Component.overlaps (a b : Component) : Bool :=
  a.oecd == b.oecd && a.bearer == b.bearer && a.level == b.level &&
    (a.chargeId.isNone || b.chargeId.isNone || a.chargeId == b.chargeId)

structure Group where
  name : String
  statute : String
  component : Component
  /-- none: no new facts; error: present but invalid/unknown/unsupported.
  Rejected eligibility must use the country's ordinary treatment, not legacy
  favorable flags. Every accepted view preserves the economic resource ledger. -/
  views : List (CanonGlobal → Except String (Option CanonGlobal))

def Group.project (p : Group) (g : CanonGlobal) : Except String (Option CanonGlobal) := do
  let mut current := g
  let mut changed := false
  for view in p.views do
    match ← view current with
    | none => pure ()
    | some next => current := next; changed := true
  return if changed then some current else none

def disjoint (ps : List Group) : Bool :=
  ps.zipIdx.all fun (p, i) => (ps.drop (i + 1)).all fun q => !p.component.overlaps q.component

def selectedDue (s : Component) (cs : List Charge) : Int :=
  (cs.filter s.matches).foldl (fun sum c => sum + c.due) 0

/-- A diagnostic for another explicitly numbered heading cannot disable this
component. Unscoped diagnostics remain conservative until the country owner
establishes that they are irrelevant to its selected facts. -/
def uncertain (s : Component) (notes : List String) : Bool :=
  notes.any fun note =>
    let tagged := Oecd.all.any fun o => note.startsWith o.code
    !tagged || note.startsWith s.oecd.code

def evaluate (m : GlobalModel) (ps : List Group) (args : List String) (g : CanonGlobal) : List Charge × List String :=
  let active := ps.map fun p => (p, p.project g)
  if active.all (fun (_, r) => match r with | .ok none => true | _ => false) then ([], []) else
  if !disjoint ps then ([], ["component projections: overlapping component selectors"]) else
  let original := m.computeGlobal args g
  active.foldl (fun (acc : List Charge × List String) (p, result) =>
    match result with
    | .ok none => acc
    | .error message => (acc.1, acc.2 ++ [p.name ++ ": " ++ message])
    | .ok (some projected) =>
      let revised := m.computeGlobal args projected
      if original.notModelled.contains p.component.oecd || revised.notModelled.contains p.component.oecd then
        (acc.1, acc.2 ++ [p.name ++ ": selected component not modelled"])
      else if uncertain p.component original.unsupported || uncertain p.component revised.unsupported then
        (acc.1, acc.2 ++ [p.name ++ ": source model has unresolved unsupported inputs"])
      else
        let d := selectedDue p.component revised.charges - selectedDue p.component original.charges
        if d == 0 then acc else
        (acc.1 ++ [flatCharge p.component.oecd p.name d (bearer := p.component.bearer)
          (level := p.component.level) (statute := p.statute)], acc.2)) ([], [])

def wrap (m : GlobalModel) (ps : List Group) : GlobalModel :=
  if ps.isEmpty then m else
  let extra : Family :=
    { name := "statutory component projections", covers := [],
      run := fun args g _ => (evaluate m ps args g).1 }
  { m with
    families := m.families ++ [extra]
    unsupported := fun args g => m.unsupported args g ++ (evaluate m ps args g).2 }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem wrap_empty (m : GlobalModel) : wrap m [] = m := by simp [wrap]

end ComponentProjection
