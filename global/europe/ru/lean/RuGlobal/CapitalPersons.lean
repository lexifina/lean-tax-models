import RuGlobal.G3Gains0
import RuGlobal.FamilyIds

/-! Tax Code210(6),224(1.1),225(1.1): disposal bases belong to each individual.
Both2025/2026; official source versions, quotes and conditions:
owners/RU/CAPITAL_PERSONS_SOURCE.md. No change to the existing rate or relief rules. -/
namespace RuGlobal.CapitalPersons
open TaxKernel TaxKernel.Global

def people (g : CanonGlobal) : List Nat :=
  (g.disposals.map (·.person)).eraseDups

def inYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def validPeople (g : CanonGlobal) : Bool :=
  g.disposals.all fun d => d.person < g.household.adults.length

def splitNeeded (g : CanonGlobal) : Bool :=
  g.entity != .company && inYear g && validPeople g && (people g).length > 1

def wrapFamily (f : Family) : Family :=
  if (f.id != some RuGlobal.FamilyIds.fam1100AgentG3) then f else
  { f with run := fun args g prev =>
      if !splitNeeded g then f.run args g prev else
      (people g).flatMap fun i =>
        let part := { g with disposals := g.disposals.filter (·.person == i) }
        (f.run args part prev).map fun c =>
          { c with event := c.event ++ s!" adult {i + 1}" } }

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || !inYear g || g.disposals.isEmpty then [] else
  if !validPeople g then
    ["1100 Disposal allocation: person must identify a declared adult; original calculation retained because an index is out of range (grade C)"]
  else if splitNeeded g then
    ["1100 Disposals are calculated separately for each stated adult taxpayer. Existing eligibility and gain-base rules are retained; this allocation does not resolve special-status tariffs, deductions or annual reconciliation with other investment families (grade C)"]
  else []

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.CapitalPersons
