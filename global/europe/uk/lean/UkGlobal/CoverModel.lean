import UkGlobal.Cover2
import UkGlobal.FamilyIds

/-! # United Kingdom: the released model with the optional inputs (`Cover`, `Cover2`)

`wrap` keeps every released family and the PIT line; a family is replaced only on a line that carries one of its
optional keys (`unlessF`, `unlessF_off`), and the added families return nothing without them. -/

namespace UkGlobal.Cover
open TaxKernel TaxKernel.Global Lean

/-- Run `alt` instead of the family when `p` holds, else the family unchanged. -/
def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) :
    Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) :
    (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]

def extraFamily (Y : Yr) : Family :=
  { name := "1100 optional inputs: benefits in kind, investment reliefs, pensions, foreign income, carer's allowance", covers := [],
    run := fun args g _ => if g.entity == .company then [] else
      bikCharges Y args g ++ invCharges Y args g ++ penCharges Y args g ++ figCharges Y args g ++ carerCharges Y args g }

def overrideF (Y : Yr) (f : Family) : Family :=
  if (f.id == some UkGlobal.FamilyIds.fam1100CgtOnDisposals) then
    unlessF f (fun g => g.entity != .company && !g.disposals.isEmpty && (coverDisposals g || hasOptionalHouseholdIncome g)) (fun args g _ => cgtChargesFull Y args g)
  else if (f.id == some UkGlobal.FamilyIds.fam4300InheritanceTax) then unlessF f estateOverride (fun args g prev => f.run args (estateG g) prev)
  else if (f.id == some UkGlobal.FamilyIds.fam4400TransferDuties) then unlessF f sdltOverride (fun args g prev =>
    f.run args (sdltG g) prev ++ devolvedMultiDwellingCharges g)
  else if (f.id == some UkGlobal.FamilyIds.fam4100CouncilTaxAndBusinessRates) then unlessF f ratesOverride (fun args g prev => ratesCharges f args g prev)
  else if (f.id == some UkGlobal.FamilyIds.fam5111Vat5121TobaccoAndAlcoholDuty) then unlessF f vatOverride (fun args g prev => f.run args (vatG g) prev ++ (if g.entity == .company then datedVat g else []))
  else if (f.id == some UkGlobal.FamilyIds.fam5121HydrocarbonOilDuty) then unlessF f vatOverride (fun args g prev => f.run args (vatG g) prev)
  else if (f.id == some UkGlobal.FamilyIds.fam1200CorporationTax) then unlessF f ctOverride (fun args g prev => f.run args (ctG g) prev)
  else f

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c => withBenefits Y args (m.pit args c) c.raw,
    families := m.families.map (overrideF Y) ++ [extraFamily Y, extraFamily2 Y],
    unsupported := fun args g =>
      let u := m.unsupported args g
      if coverDisposals g then u.filter (fun s => s != "business asset disposal relief and investors' relief not modelled") else u }

def model25 : GlobalModel := wrap y25 UkGlobal.model
def model26 : GlobalModel := wrap y26 UkGlobal.Y2026.model

def dated : DatedModel := { base := model25, years := [UkGlobal.Y2024.model, model26] }

end UkGlobal.Cover
