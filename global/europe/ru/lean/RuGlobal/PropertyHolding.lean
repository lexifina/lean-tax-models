import RuGlobal.G3Gains0
import RuGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import RuGlobal.FamilyIds

/-! Federal property holding periods, Tax Code217.1(2)-(4), both2025/2026.
Official source/version/hashes and full condition register: owners/RU/PROPERTY_HOLDING_SOURCE.md.
«пять лет» is60complete months; «три года» is36; «и более» includes the boundary.
heldMonths is the legally reckoned ownership period; dates/tacking are not reconstructed. -/
namespace RuGlobal.PropertyHolding
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def threeYear (raw : Json) : Bool :=
  ["inheritance", "spouseGift"].contains (TaxKernel.K.«acquiredBy».str raw) ||
  ["inheritance", "closeFamilyGift", "personalFund", "privatisation", "lifeMaintenance", "soleResidence"].contains
    (TaxKernel.K.«ruPropertyThreeYearGround».str raw)

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let raw := (TaxKernel.K.«disposals».arr g.raw).toList
  { g with disposals := g.disposals.zipIdx.map fun (d, i) =>
      if !d.kind.isRealEstate then d else
      let minimum : Nat := if threeYear (raw[i]?.getD Json.null) then 36 else 60
      -- Only the inherited classifier reads this temporary holding value.
      -- 37selects its exempt class;0selects its ordinary taxable class.
      -- Monetary amounts and the caller's canonical/raw input remain unchanged.
      { d with heldMonths := if minimum ≤ d.heldMonths then 37 else 0 } }

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || !g.disposals.any (fun d => d.kind.isRealEstate) then [] else
  ["1100 Property holding period: federal ordinary-individual scope; heldMonths must be the statutory period (continuous in2026, with applicable tacking). Three-year grounds require stated qualifying acquisition/sole-residence facts. Regional reductions, multi-child replacement exemption, business-use/foreign-agent exclusions and special rates are not resolved by this correction (grade C)"]

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if (f.id == some RuGlobal.FamilyIds.fam1100AgentG3) then { f with run := fun args g prev => f.run args (adjusted g) prev } else f
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.PropertyHolding
