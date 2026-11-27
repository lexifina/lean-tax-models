import MrGlobal.Property
import MrGlobal.Transfers
import TaxKernel.Global2

namespace MrGlobal.Registration
open TaxKernel TaxKernel.Global

def roundCharge (ch : Charge) : Charge :=
  if ch.base ≤ 0 then ch else
  let relieved := toMultiple .down 10 ch.base
  let gross := max 100 (divR .halfUp (200 * relieved) BP)
  { ch with relieved, gross, due := gross - ch.credit,
            statute := ch.statute ++ "; CGI arts. 303, 308, 333(2): « dizaine d’Ouguiya inférieure », « 100 Ouguiya », « à l’Ouguiya le plus voisin »" }

def depositGiftEvents (g : CanonGlobal) : List String :=
  (transfersX g).zipIdx.filterMap fun ((transfer, facts), index) =>
    if transfer.kind == .gift && facts.assetKind == some .deposits && transfer.statutoryValue > 0 &&
        transfer.homeValue ≤ 0 && transfer.businessValue ≤ 0 && facts.realPropertyValue ≤ 0 then
      some s!"transfer {index + 1} (gift)"
    else none

def withRegistration (m : GlobalModel) : GlobalModel :=
  let families := m.families.map fun family =>
    if family.name == MrGlobal.mutImm.name then
      { family with run := fun args g prior => (family.run args g prior).map roundCharge }
    else if family.name == MrGlobal.donation.name then
      { family with run := fun args g prior =>
          let deposits := depositGiftEvents g
          (family.run args g prior).filter fun charge => !deposits.contains charge.event }
    else family
  { m with families, unsupported := fun args g =>
      m.unsupported args g ++ (depositGiftEvents g).map fun event =>
        s!"4400 CGI arts. 325–326, {event}: deposit-only gift outside proportional registration duty; fixed instrument duty not computed" }

def withDatedRegistration (m : DatedModel) : DatedModel :=
  { m with base := withRegistration m.base, years := m.years.map withRegistration }

end MrGlobal.Registration
