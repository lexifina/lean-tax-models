import PtGlobal.CxeConcepts
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import PtGlobal.ChargeIds

/-!
# Portugal: individual state-surcharge base within a tax group

CIRC art. 87-A(3): "incidem sobre o lucro tributável apurado na declaração
periódica individual de cada uma das sociedades do grupo, incluindo a da
sociedade dominante". Same provision in 2025 and 2026; AT current text,
latest amendment Lei 114/2017. Source URL/hash, article 69/70/71 conditions and
remaining group eligibility limits: owners/PT/GROUP_BASE_REVIEW.md.

The generated current-period group-loss adjustment also reaches this individual
charge. Recompute only that charge with groupLossClaimed neutral, retaining all
other individual adjustments and all original central/municipal charges. No
new rate, election or eligibility condition is introduced.
-/
namespace PtGlobal.GroupStateBase
open Lean TaxKernel TaxKernel.Global

def stateCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.isId PtGlobal.ChargeIds.DerramaEstadual

def individual (g : CanonGlobal) : CanonGlobal :=
  let co := TaxKernel.K.«groupLossClaimed».setInt (CxeConcepts.coJ g) 0
  { g with company := parseCompany co, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def wrapFamily (f : Family) : Family :=
  if !f.covers.contains .cit then f else
  { f with run := fun args g previous =>
      let cs := f.run args g previous
      if g.entity == .company && TaxKernel.K.«groupLossClaimed».int (CxeConcepts.coJ g) > 0
          && cs.any stateCharge then
        let own := (f.run args (individual g) previous).find? stateCharge
        cs.map fun c => if stateCharge c then own.getD c else c
      else cs }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end PtGlobal.GroupStateBase
