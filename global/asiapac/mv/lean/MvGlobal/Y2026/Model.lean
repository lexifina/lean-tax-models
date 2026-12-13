import TaxKernel.Global2
import MvGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import MvGlobal.FamilyIds

/-!
# MV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mv.json` (rows of build/bB15/gap_snapshot.json) by builder B15. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mv_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Goods and services tax (two periods) | same (A): Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/20 |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace MvGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Read Law5/2026 rates/date; declared customs value follows the held article6 CIF/C-and-F base.
The public consolidation ends in2000, so intervening valuation amendments remain qualified. -/
def tobaccoCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw).toList.getD i Lean.Json.null
    let declared := TaxKernel.K.«customsValue».int j (-1)
    let priced : Spend := { s with amount := if declared >= 0 then declared else s.amount }
    ((MvGlobal.Z2Excise1.sel MvGlobal.Z2Excise1.rules26 g priced x).filter fun e =>
      (MvGlobal.Z2Excise1.lacks e priced x).isNone).map fun e =>
        let c := e.toCharge g.year priced x
        { c with statute := c.statute ++ "; Read officialgazette Law5/2026 articles3/6 andcover:4MVR/stick+30%from2July2026; otherHS24goods200%, nicotinegum/patch0%separatescopeuncomputed. Prior8MVR/50% retained: carried forward, 2026 unverified, original2024amendment unread. Read officialmvlaw31/79consolidation1184 article6: insuredCIF/uninsuredC-and-F value; publicconsolidationends2000, laterbaseamendments unread. " ++
          (if declared >= 0 then "Declaredconsumption.customsValue used asstatutoryimportvalue; classification/import/reliefs assumed." else "No declaredcustomsValue: inheritedretailamountproxy retained, carried forward, 2026 unverified; thisamountisnotverifiedcustomsduty.") }

def tobaccoFamily26 : Family := Family.withFamilyId (
  { MvGlobal.Z2Excise1.family26 with run := fun _ g _ => tobaccoCharges26 g }) MvGlobal.FamilyIds.fam5121ImportDutyOnTobaccoAgentZ2

def tobaccoNotes26 (g : CanonGlobal) : List String :=
  MvGlobal.Z2Excise1.notes26 g ++
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["2026tobaccoimportduty: Law5/2026chapter24rates/from2Julyread; declaredconsumption.customsValue isinsuredCIF or uninsuredC-and-F perheldarticle6. Withoutthatvalue, retailproxy carried forward, 2026 unverified. Publicprincipalconsolidationends2000; laterbaseamendments, original2024rate andHSclassification/reliefs unread. Bidi/heatedsticks/nicotinereplacementseparatescopeuncomputed."] else [])

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MvGlobal.model.families.filter fun f => ["5111 Goods and services tax (two periods)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Goods and services tax (two periods)" => .same "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (administration), Export-Import Act amendment 5/2026 (tobacco), Pension Act amendment 4/2026, Zakat Act 27 ... (builder B15, A)"
  | "1200 corporate income tax and withholding" =>
    .same "Maldives Government Gazette laws list (gazette.gov.mv, Law 1/2025-29/2025 and 1/2026-20/2026, numbering complete): company rates not amended; Law 11/2026 (31.8.2026) adds art. 27 (n), (r) (s. 55 (b) final for a non-resident with a PE), Law 18/2026 (interest limitation) applies from 1.1.2027 (research mv 2, reviewer R18, A); Income Tax Act s. 55 (a) rates (rent, royalty, interest, dividends, technical fees 10 %) unchanged in 2026 (Law 11/2026 amends s. 55 (b) only); s. 55 (b) withholding on payments to non-resident contractors 5 -> 10 % from 31.8.2026 (Law 11/2026 s. 2): not modelled, no payment kind for contracts (research mv 3, reviewer R18, A) (builder B15)"
  | "5121 Import duty on tobacco (reviewer Z2)" => .replace [tobaccoFamily26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (administration), Export-Import Act amendment 5/2026 (tobacco), Pension Act amendment 4/2026, Zakat Act 27/2025, Tourism Act amendments 2/2025 and 26/2025; none creates a payroll, property, wealth, inherita ... (research A; builder B15)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ... (builder B15)" },
               { oecd := .propertyRecurrent, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ... (builder B15)" },
               { oecd := .wealth, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ... (builder B15)" },
               { oecd := .estate, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ... (builder B15)" },
               { oecd := .transactions, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ... (builder B15)" }],
    notes := ["MV 2026: kernel 2.10.0 dated model; family statuses in MvGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => tobaccoNotes26 g ++ [] ++ droppedNotes args g ++
      (if g.entity == .company then ["1200 ITA s. 55 (b): withholding on payments to non-resident contractors is charged on company.paymentsAbroad records of kind contractor (5 % to 30.8.2026, 10 % from 31.8.2026 by the record's date; no date: 10 %); s. 27 (the withheld amount as the final tax of a non-resident with a permanent establishment) not modelled"] else []) ++
      (if g.entity == .household && g.household.adults.any (fun a => a.age ≥ 16 && a.age < 65 && a.wages > 0) then ["2200 Pension Act (Law 8/2009) s. 14 (ހ): employer Maldives Retirement Pension Scheme contribution modelled at the statutory minimum 7 % of wages for employed adults aged 16 to 65; basic-wage component adjustments (s. 33), regulatory contribution bounds (s. 14 (ހ)), optional employer-only funding (s. 14 (ބ)), and foreign-employee rules (s. 12 (ކ)-(އ)) not modelled"] else []) }

/-- Income Tax Act (Law 25/2019) s. 55 (b): tax withheld from payments to non-resident contractors, 5 % of the gross
payment; Law 11/2026 s. 2 (in force 31.8.2026): 10 %. Read from `company.paymentsAbroad` records whose `kind` is
`contractor`; the record's `date` picks the rate (no date: the rate in force at the end of 2026). -/
def contractorFamily26 : Family :=
  { name := "1200 withholding on payments to non-resident contractors (ITA s. 55 (b))", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
      ((TaxKernel.K.«paymentsAbroad».arr company).toList.zipIdx.filter fun (r, _) => TaxKernel.K.«kind».str r == "contractor").map
        fun (r, i) =>
          let d := TaxKernel.K.«date».str r
          let bp : Int := if d != "" && d < "2026-08-31" then 500 else 1000
          charge .cit "Withholding tax on payments to non-resident contractors" (TaxKernel.K.«amount».int r) id
            (fun b => (if b > 0 then b else 0) * bp / 10000)
            (event := s!"payment {i + 1} (contractor)") (bearer := .withheld)
            (statute := "Income Tax Act (Law 25/2019) s. 55 (b): 5 % of the gross payment; Law 11/2026 s. 2: 10 % from 31.8.2026") }

/-- Maldives Pension Act (Law 8/2009) s. 14 (ހ) (official Attorney General consolidations 1102, eff. 5.8.2019, and
1310, Law 4/2026, eff. 21.5.2026; s. 14 (ހ) unchanged in 2026):
"ދިވެހިރާއްޖޭގެ ރިޓަޔަރމަންޓް ޕެންޝަން ސްކީމުގެ ބައިވެރިއަކު ކަމުގައިވާ ކޮންމެ މީހެއްގެ ޕެންޝަނަށް ބަލާ މުސާރައިގެ
(ޕެންޝަނަބަލް ވޭޖްގެ) މަދުވެގެން %7 އެމުވައްޒަފަކު، އަދި ޕެންޝަނަބަލް ވޭޖްގެ މަދުވެގެން %7 އެމުވައްޒަފަކަށް
ވަޒީފާދީފައިވާ ފަރާތުން، ސްކީމަށް ދައްކަންވާނެއެވެ. މިގޮތުން ސްކީމަށް ފައިސާ ދެއްކުމަށް ހަމަޖެހިފައިވަނީ އުމުރުން
16 އަހަރާއި 65 އަހަރާ ދެމެދުގެ ވަޒީފާ އަދާކުރާ މުވައްޒަފުންނަށެވެ. 65 އަހަރުން މަތީގެ މީހުންގެ މައްޗަށް ސްކީމަށް
ފައިސާ ދެއްކުމަށް ހަމަޖެހިފައެއް ނުވެއެވެ."
Employer contributes at least 7 % of pensionable wage (modelled as wages, matching `MvTax.pensionRate`) for employed
adults aged 16 to 65 (`age ≥ 16 && age < 65`). Employer contributions under Law 8/2009 are exempt in the employee's
hands under Income Tax Act (Law 25/2019) s. 12 (ޗ) and Income Tax Regulation 2020/R-21 s. 31 (ހ). -/
def employerPensionFamily26 : Family :=
  { name := "2200 employer pension contribution (Pension Act 8/2009 s. 14 (ހ))",
    covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity != .household then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.age ≥ 16 && a.age < 65 && a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Maldives Retirement Pension Scheme (employer 7 %)"
          a.wages pos (fun b => divR .halfUp (MvTax.pensionRate * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Maldives Pension Act (Law 8/2009) s. 14 (ހ) (consolidations 1102 and 1310, Law 4/2026): at least 7 % of pensionable wage by employer for employed participants aged 16 to 65") }

def model : GlobalModel :=
  { MvGlobal.model.forYear plan with
    families := (MvGlobal.model.forYear plan).families ++ [contractorFamily26, employerPensionFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MvGlobal.model.families.all fun f => (f.name == "5121 Import duty on tobacco (reviewer Z2)") == (f.id == some MvGlobal.FamilyIds.fam5121ImportDutyOnTobaccoAgentZ2)
#guard model.families.all fun f => (f.name == "5121 Import duty on tobacco (reviewer Z2)") == (f.id == some MvGlobal.FamilyIds.fam5121ImportDutyOnTobaccoAgentZ2)
private def hh26 (age : Nat) : CanonGlobal :=
  match Lean.Json.parse s!"\{\"id\": \"h\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"household\", \"household\": \{\"adults\": [\{\"age\": {age}, \"wages\": 1234567}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default

private def co26 (date : String) : CanonGlobal :=
  match Lean.Json.parse s!"\{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": \{\"profit\": 0, \"paymentsAbroad\": [\{\"kind\": \"contractor\", \"amount\": 1234567, \"date\": \"{date}\"}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default

-- provenance: statute (Pension Act s. 14 (ހ) employer «%7», ages «16 އަހަރާއި 65 އަހަރާ ދެމެދުގެ»: 1,234,567 x 7 % = 86,419.69 -> 86,420 at ages 16 and 64; none at 15 and 65)
#guard (employerPensionFamily26.run [] (hh26 16) []).map (·.due) == [86420]
#guard (employerPensionFamily26.run [] (hh26 64) []).map (·.due) == [86420]
#guard (employerPensionFamily26.run [] (hh26 15) []).map (·.due) == []
#guard (employerPensionFamily26.run [] (hh26 65) []).map (·.due) == []
-- provenance: statute (same ages: the s. 14 (ހ) scope note is given at 16 and 64, not at 15 or 65)
#guard ((model.unsupported [] (hh26 16)).any (·.startsWith "2200")) && ((model.unsupported [] (hh26 64)).any (·.startsWith "2200"))
#guard !((model.unsupported [] (hh26 15)).any (·.startsWith "2200")) && !((model.unsupported [] (hh26 65)).any (·.startsWith "2200"))
-- provenance: statute (ITA s. 55 (ށ) before Law 11/2026: 5 % to 30.8.2026: 1,234,567 x 5 % = 61,728.35 -> 61,728; from 31.8.2026 «%10»: 123,456)
#guard (contractorFamily26.run [] (co26 "2026-08-30") []).map (·.due) == [61728]
#guard (contractorFamily26.run [] (co26 "2026-08-31") []).map (·.due) == [123456]

end MvGlobal.Y2026

namespace MvGlobal
open TaxKernel TaxKernel.Global

/-- MV with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end MvGlobal
