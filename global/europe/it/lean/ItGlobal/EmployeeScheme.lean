import TaxKernel.Global2
import ITTax.EmployeeScheme

/-! Pass the existing global employee scheme facts to the household calculation. -/
namespace ItGlobal.EmployeeScheme
open TaxKernel TaxKernel.Global Lean

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if (ITTax.EmployeeScheme.cigsCovered g.year g.raw).isNone then c else
  match c.raw with
  | .obj _ =>
    let raw := ["itCigsScope", "itCigsPriorSixMonthMeanMilliEmployees"].foldl
      (fun j k => match g.raw.getObjVal? k with
        | .ok v => j.setObjVal! k v
        | .error _ => j) c.raw
    { c with raw }
  | _ => c

def wrap (m : GlobalModel) : GlobalModel := { m with route := route m }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end ItGlobal.EmployeeScheme
