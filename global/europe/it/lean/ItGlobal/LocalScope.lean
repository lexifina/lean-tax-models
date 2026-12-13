import ItGlobal.MF
import ITTax.LocalScope

/-! Preserve household fiscal-domicile facts at the global input boundary.
Household-specific nonempty values take precedence over envelope values.
Only residence fields are forwarded; asset/vehicle locations are separate. -/
namespace ItGlobal.LocalScope
open TaxKernel TaxKernel.Global Lean

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then c else
  match c.raw with
  | .obj _ =>
    let raw := ["region", "municipality"].foldl (fun j k =>
      if ITTax.LocalScope.place j k != "" || ITTax.LocalScope.place g.raw k == "" then j
      else match g.raw.getObjVal? k with
        | .ok v => j.setObjVal! k v
        | .error _ => j) c.raw
    { c with raw }
  | _ => c

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := route m
    unsupported := fun args g =>
      (if g.year == 2026 then ItGlobal.Other.bolloNotes26 g (m.unsupported args g)
       else m.unsupported args g) ++
      (if g.entity == .company then [] else ITTax.LocalScope.notes g.year (route m g).raw) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

/-- Apply domicile routing before the correction family captures its PIT model. -/
def withCorrections : DatedModel :=
  let d := dated ItGlobal.MF.before
  { base := ItGlobal.MF.withMF d.base, years := d.years.map ItGlobal.MF.withMF }

end ItGlobal.LocalScope
