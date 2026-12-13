import TdGlobal.NewEnterprise
import TaxKernel.Keys
import TaxKernel.KeyRead
import TdGlobal.ChargeIds

namespace TdGlobal.TrainingCredit
open Lean TaxKernel TaxKernel.Global

-- provenance: statute (Loi n°008/AN/SENAT/2025 (LF 2026) art. 47 II-III, CIFP rates 30 % / 35 %; art. 47 I real or simplified regime, CGI art. 229 IV: simplified from 50 millions)
def cifpRate : Nat := 30
def cifpRateWomen : Nat := 35
def cifpTurnoverMin : Nat := 50000000

private def cite := "Loi n°008/AN/SENAT/2025, art. 47 I–V (1 janvier 2026), crédit d’impôt formation professionnelle, imputé sur l’IS du même exercice."

private def dayKey (row : Json) (key : String) : Except String Nat := do
  let text := strField row key
  if !validDate text then throw s!"{key}: valid calendar date required"
  let some value := dateKey? text | throw s!"{key}: invalid date"
  return value

private def timely (finish filed : Nat) :=
  let next := finish / 10000 * 12 + (finish / 100 % 100 - 1) + 2
  let year := next / 12
  let month := next % 12 + 1
  let last := min (finish % 100) (monthDays year month)
  finish < filed && filed < year * 10000 + month * 100 + last

private def claimAmount (row : Json) : Except String Nat := do
  let some cost := (row.getObjVal? TaxKernel.K.«costXaf».name).toOption.bind (·.getNat?.toOption) | throw "documented nonnegative training cost in XAF required"
  if cost == 0 then return 0
  if TaxKernel.K.«appliedAtDgi».optBool row == some false then
    if (row.getObjVal? TaxKernel.K.«filedAtDgiOn».name).isOk then throw "conflicting DGI filing facts"
    return 0
  if TaxKernel.K.«programmeAttached».optBool row == some false || TaxKernel.K.«costEvidenceAttached».optBool row == some false then return 0
  if TaxKernel.K.«directTrainingOfOwnStaff».optBool row != some true then throw "direct training of the enterprise’s own staff not established"
  if TaxKernel.K.«programmeAttached».optBool row != some true || TaxKernel.K.«costEvidenceAttached».optBool row != some true then throw "DGI request must include the programme and evidence of cost"
  let expense ← dayKey row "costIncurredOn"
  let finish ← dayKey row "trainingEndedOn"
  let filed ← dayKey row "filedAtDgiOn"
  if expense / 10000 != 2026 || finish / 10000 != 2026 then throw "cost and training in the verified 2026 exercise not established"
  if !timely finish filed then throw "timely DGI filing not established; deadline-day computation or extension not assessed"
  let group := TaxKernel.K.«participantGroup».str row
  let promoted := (row.getObjVal? TaxKernel.K.«allPromotedWithinCompanyOn».name).isOk
  let rate ← if group == "menOnly" then pure cifpRate else do
    if !["womenOnly", "mixed"].contains group then throw "participant and promotion facts required for the rate"
    if !promoted && TaxKernel.K.«anyPromotedAfterTraining».optBool row == some false then pure cifpRate else do
      if group != "womenOnly" || !promoted then throw "mixed or unresolved promotion costs not allocated"
      if (row.getObjVal? TaxKernel.K.«anyPromotedAfterTraining».name).isOk && TaxKernel.K.«anyPromotedAfterTraining».optBool row != some true then throw "conflicting promotion facts"
      let promotion ← dayKey row "allPromotedWithinCompanyOn"
      if promotion ≤ finish || promotion > filed || promotion / 10000 != 2026 then throw "subsequent promotion within the company not established by filing in the exercise"
      pure cifpRateWomen
  if cost * rate % 100 != 0 then throw "fractional-XAF credit rounding not verified"
  return cost * rate / 100

private def available (g : CanonGlobal) (company : Json) (claims : Array Json) : Except String Int := do
  if !NewEnterprise.ordinaryCompany 2026 g then throw "interaction with new-enterprise relief or its floor not established"
  let sectors := (companySectors g).getD []
  if sectors.any (["petroleum", "mining", "refinery", "petrochemical"].contains ·) then throw "special sector conventions not verified"
  if (company.getObjVal? TaxKernel.K.«fiscalYearEnd».name).isOk && TaxKernel.K.«fiscalYearEnd».str company != "2026-12-31" then throw "non-calendar exercise not assessed"
  let regime := TaxKernel.K.«profitRegime».str company
  if (company.getObjVal? TaxKernel.K.«profitRegime».name).isOk then
    if !["real", "simplified"].contains regime then throw "assessment on actual or simplified profit not established"
  else if !((company.getObjVal? TaxKernel.K.«turnover».name).toOption.bind (·.getNat?.toOption)).any (· ≥ cifpTurnoverMin) then
    throw "turnover does not establish real or simplified assessment; actual assessment regime required"
  let mut ids : List String := []
  let mut total : Nat := 0
  for row in claims do
    let id := TaxKernel.K.«programmeId».str row
    if id.isEmpty || ids.contains id then throw "missing or duplicate programme identifier; costs must not overlap"
    ids := id :: ids
    total := total + (← claimAmount row)
  let amount : Int := total
  if amount == 0 then return 0
  if NewEnterprise.outsideOrdinary g then throw "ordinary annual company assessment not established"
  let regular := R4.regularStep (NewEnterprise.profitRegime g) 20000 g.company
  if regular - amount < TdGlobal.minT.amount g.company then throw s!"calculated credit {amount} XAF; minimum-tax interaction or two-exercise carryforward not assessed; no refund assumed"
  return amount

private def assessment (g : CanonGlobal) : Option (Except String Int) := do
  guard (g.entity == .company)
  let company := R4.companyJson g
  let claims ← (company.getObjVal? TaxKernel.K.«trainingClaims».name).toOption
  let .arr entries := claims | return .error "trainingClaims must list distinct training applications"
  guard (!entries.isEmpty)
  return available g company entries

-- L057 (reviewer D13): the corporate family's annual CIT charge by its typed id (citR's chargeId, kept by the NewEnterprise
-- rewrites); the family's other charges are withheld
private def annual (entry : Charge) := entry.isId TdGlobal.ChargeIds.ImpotSurLesSocietes

def attach (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family => if !family.isFamily TdGlobal.corporate then family else
      { family with run := fun args g previous =>
          let entries := family.run args g previous
          match assessment g with
          | none => entries
          | some (.ok 0) => entries
          | some (.error _) => entries.filter (fun entry => !annual entry)
          | some (.ok amount) => entries.map fun entry => if !annual entry then entry else
            { entry with credit := entry.credit + amount, due := entry.due - amount, statute := entry.statute ++ "; " ++ cite } }
    unsupported := fun args g => model.unsupported args g ++ (match assessment g with
      | some (.error reason) => [s!"LF 2026 art. 47: {reason}; annual CIT after training credit not computed."]
      | _ => []) }

end TdGlobal.TrainingCredit
