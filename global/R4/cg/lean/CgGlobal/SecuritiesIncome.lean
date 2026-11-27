import CgGlobal.Y2026.Model

/-!
CG resident-person securities income, 2026 only. Law42-2025, art47, CGI103,
105C,107,108,109(g),110: 「Le taux ... est fixé à15%」; base is
「la différence entre le prix de cession et le prix d'acquisition」.
Original PDF, hash, year and scope: cover/SG1/CG_GAIN_EVIDENCE.json.
Prior losses run through31December of the third year following disposal.
-/
namespace CgGlobal.SecuritiesIncome
open TaxKernel TaxKernel.Global Lean

def security (d : Disposal) : Bool :=
  [.listedShares, .unlistedShares, .bonds].contains d.kind
def resident (g : CanonGlobal) : Bool :=
  boolField g.household.raw "taxResident" true &&
    (arrField g.household.raw "adults").all (fun j => boolField j "taxResident" true)
def special (j : Json) : Bool :=
  ["foreign", "undisclosed", "liquidation", "reorganisation", "gift"].any (fun k => boolField j k false)
def hasCost (j : Json) : Bool :=
  match j.getObjVal? "cost" with
  | .ok (.num _) => true
  | _ => false
def incomplete (g : CanonGlobal) (person : Nat) : Bool :=
  let raw := (arrField g.raw "disposals").toList
  (g.disposals.zipIdx).any fun (d,i) => security d && d.person == person &&
    (special (raw.getD i Json.null) || !hasCost (raw.getD i Json.null) || d.proceeds < d.cost)
def carried (g : CanonGlobal) (person : Nat) : Int :=
  let losses := (arrField g.household.raw "cgSecuritiesLossCarryforward").toList.filter fun j =>
      intField j "person" 0 == Int.ofNat person && intField j "year" 0 >= 2023 && intField j "year" 0 < 2026
  losses.foldl (fun s j => s + pos (intField j "amount" 0)) 0
def base (g : CanonGlobal) (person : Nat) : Int :=
  pos (((g.disposals.filter fun d => security d && d.person == person).foldl
    (fun s d => s + d.proceeds - d.cost) 0) - carried g person)
def family : Family :=
  { name := "1100 IRCM: resident individual securities income (2026)"
    covers := [.pit]
    run := fun _ g _ =>
      if g.entity != .household || !resident g then [] else
      ((arrField g.household.raw "adults").toList.zipIdx).filterMap fun (_,i) =>
        if incomplete g i || !(g.disposals.any fun d => security d && d.person == i) then none else
        some (charge .pit "IRCM (cessions de valeurs mobilières, 15%)" (base g i) id
          (fun b => divR .down (15*b) 100) (event := s!"securities person {i+1}")
          (statute := "Loi42-2025 art47; CGI103,105C,107-110A (2026): resident declared domestic sale; actual prices; eligible supplied prior losses; no separate incidental-cost deduction")) }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .household || !(g.disposals.any security) then [] else
  (if !resident g then ["IRCM securities: nonresident issuer registration and related ownership during the preceding365days are not computed."] else []) ++
  (if ((arrField g.household.raw "adults").toList.zipIdx).any (fun (_,i) => incomplete g i) then
    ["IRCM securities: missing cost, foreign tax-base adjustment, current loss ordering, undisclosed income or special transfer classification is not computed for the affected person."] else [])
def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != "2026" then m else
  { m with
    families := m.families ++ [family]
    unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CgGlobal.SecuritiesIncome
