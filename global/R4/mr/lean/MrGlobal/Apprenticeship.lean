import MrGlobal.Social
import TaxKernel.Global2

namespace MrGlobal.Apprenticeship
open TaxKernel TaxKernel.Global

def roundCharge (ch : Charge) : Charge :=
  let relieved := toMultiple .down 10 ch.base
  let gross := divR .down (60 * relieved) BP
  { ch with relieved, gross, due := gross - ch.credit,
            statute := ch.statute ++ "; CGI art. 152: « La base d’imposition est arrondie à la dizaine d’Ouguiya inférieure. »" }

def withApprenticeship (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map fun family =>
      if family.name == MrGlobal.ta.name then
        { family with run := fun args g prior => (family.run args g prior).map roundCharge }
      else family }

def withDatedApprenticeship (m : DatedModel) : DatedModel :=
  { m with base := withApprenticeship m.base, years := m.years.map withApprenticeship }

end MrGlobal.Apprenticeship
