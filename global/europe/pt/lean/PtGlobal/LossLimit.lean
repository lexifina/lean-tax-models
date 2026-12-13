import PtGlobal.CxeConcepts
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import PtGlobal.ChargeIds

/-!
# Portugal: prior-loss deduction ceiling, 2025 and 2026

CIRC art. 52(2), Lei 24-D/2022: "não pode exceder ... 65 % do respetivo
lucro tributável". Art. 228 of that law preserves Lei 27-A/2020 art. 11(2):
"elevado em 10 pontos percentuais, quando a diferença resulte da dedução de
prejuízos fiscais apurados nos períodos de tributação de 2020 e 2021".
Sources, versions, hashes and conditions: owners/PT/LOSS_LIMIT_REVIEW.md.

lossesForward denotes the eligible prior-loss pool. ptLosses2020And2021 is the
eligible 2020/2021 portion of that same pool, used only for the extra deduction.
The ordinary limit applies without a new flag. Current member losses booked
through groupLossClaimed are separate. Use the adjusted primary CIT base and
retain the existing family calculation with only the prior-loss amount capped.
-/
namespace PtGlobal.LossLimit
open Lean TaxKernel TaxKernel.Global

def primary (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.isId PtGlobal.ChargeIds.ImpostoSobreORendimentoDasPessoasColetiv

def wrapFamily (f : Family) : Family :=
  if !f.covers.contains .cit then f else
  { f with run := fun args g previous =>
      let cs := f.run args g previous
      if g.entity != .company || g.company.lossesForward <= 0 then cs else
      match cs.find? primary with
      | none => cs
      | some cit =>
        let pool := pos g.company.lossesForward
        let special := min pool (pos (TaxKernel.K.«ptLosses2020And2021».int (CxeConcepts.coJ g)))
        let cap := pos cit.base * 65 / 100 + min special (pos cit.base * 10 / 100)
        if pool <= cap then cs else
          let co := TaxKernel.K.«lossesForward».setInt (CxeConcepts.coJ g) cap
          f.run args { g with company := parseCompany co, raw := g.raw.setObjVal! TaxKernel.K.«company».name co } previous }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end PtGlobal.LossLimit
