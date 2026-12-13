import RuGlobal.F2Property9
import TaxKernel.Global.Years
import RuGlobal.FamilyIds

/-! Registration duty already computed under Code333.33(1)(22), both years.
The last paragraph requires «округляется до полных 100 рублей в меньшую сторону».
176-FZ2(57)(a), paragraph17, and8(2): effective1January2025; 275-FZ2(4)
applies its revised base rules from that date. Source and scope:
owners/RU/REGISTRATION_DUTY_SOURCE.md. No additional liability or relief. -/
namespace RuGlobal.RegistrationDuty
open TaxKernel TaxKernel.Global

def rounded (ch : Charge) : Charge :=
  if ch.oecd != .transactions || ch.bearer != .entity || ch.level != .central ||
      !ch.isId RuGlobal.ChargeIds.RegistrationDutyOwnership ||
      ch.transfer.isNone || ch.credit != 0 ||  -- L057 (reviewer D10): the transfer charge by its typed index (was its event text)
      ch.gross != ch.due || ch.due <= 0 then ch else
  let amount := ch.due / 100 * 100
  if amount == ch.due then ch else
  { ch with
    gross := amount
    due := amount
    statute := ch.statute ++ "; НК РФ ст.333.33(1)(22), последний абзац: округление до полных100рублей в меньшую сторону;2025/2026" }

def wrap (f : Family) : Family :=
  if (f.id != some RuGlobal.FamilyIds.fam4400AgentF2) then f else
  { f with run := fun args g prev =>
      let charges := f.run args g prev
      if g.entity == .household && (g.year == 2025 || g.year == 2026) then
        charges.map rounded
      else charges }

def model (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrap }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }
end RuGlobal.RegistrationDuty
