import RuGlobal.Social
import RuGlobal.Cover
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import RuGlobal.FamilyIds

/-!
Federal Russia, 2025/2026. НК РФ ст.427(1)(3), (2.2-1), (2.2-2), (5).
2025: «7,6 процента свыше ... 7,6 процента в пределах» (416-ФЗ ст.1 п.28).
2026: «7,6 процента свыше ... 15,0 процента в пределах» (425-ФЗ ст.2 п.140).
2026 base: «2979000 рублей ... с 1 января 2026 г.» (ПП1705 п.1/2).
Held official URLs, versions, hashes and scope: owners/RU/EXCHANGE_IT_LOSS_SOURCE.md.
The existing annual accreditation object denotes the ordinary private existing
employer and the legally qualifying receipt share; partial or excluded stated
profiles retain their prior treatment. No IT status is inferred from wages.
-/
namespace RuGlobal.SocialIt
open TaxKernel TaxKernel.Global Lean

def profile (g : CanonGlobal) : Json :=
  (Cover.co g).getObjValD TaxKernel.K.«itAccreditation».name

def eligible (g : CanonGlobal) : Bool :=
  let j := profile g
  let object := match j with | .obj _ => true | _ => false
  Cover.itEligible g && object && (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«itRevenueShareBp».int j 0 ≤ 10000 &&
    TaxKernel.K.«accreditationMonth».int j 1 == 1 &&
    !TaxKernel.K.«accreditationRevoked».bool j &&
    !TaxKernel.K.«disqualifyingReorganisation».bool j &&
    TaxKernel.K.«stateParticipationBp».int j 0 < 5000 &&
    !(g.year == 2026 && TaxKernel.K.«innovationProjectParticipant».bool j)

def tariff (year : Nat) : Contribution :=
  { name := "Страховые взносы (ИТ)", ceiling := -1,
    sched := if year == 2025 then Schedule.flat 760
      else Schedule.ofList [(0, 1500), (2979000, 760)] }

def statute (year : Nat) : String :=
  if year == 2025 then
    "НК РФ ст.427 п.1 пп.3, п.2.2-1, п.5;416-ФЗ ст.1 п.28: qualifying accredited IT employer, 7.6% within and above the annual base;2025"
  else
    "НК РФ ст.427 п.1 пп.3, п.2.2-2, п.5;425-ФЗ ст.2 п.140, ст.25 п.3;ПП1705 п.1-2: qualifying accredited IT employer,15% within 2979000 RUB,7.6% above;2026"

def family (f : Family) : Family :=
  if f.id != some RuGlobal.FamilyIds.fam2200 then f else
  { f with run := fun args g prev =>
      if eligible g then Social.employerCharges (tariff g.year) (statute g.year) g
      else f.run args g prev }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map family
    unsupported := fun args g =>
      let u := m.unsupported args g
      if eligible g then
        u.filter (fun s => !s.startsWith "2200 страховые взносы at the general tariff") ++
        ["2200 IT annual accreditation profile: qualifying receipts supplied under art.427(5); ordinary private existing employer, maintained full-year accreditation; corporate-history adjudication, state exceptions and partial-year changes not computed; company payroll uses the existing equal-pay convention; accident insurance is separate"]
      else u }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.SocialIt
