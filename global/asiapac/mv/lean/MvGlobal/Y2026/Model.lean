import TaxKernel.Global2
import MvGlobal.Model

/-!
# MV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Goods and services tax (two periods) | same: Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/20 |
-/

namespace MvGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Read Law5/2026 rates/date; declared customs value follows the held article6 CIF/C-and-F base.
The public consolidation ends in2000, so intervening valuation amendments remain qualified. -/
def tobaccoCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    let j := (arrField g.raw "consumption").toList.getD i Lean.Json.null
    let declared := intField j "customsValue" (-1)
    let priced : Spend := { s with amount := if declared >= 0 then declared else s.amount }
    ((MvGlobal.Z2Excise1.sel MvGlobal.Z2Excise1.rules26 g priced x).filter fun e =>
      (MvGlobal.Z2Excise1.lacks e priced x).isNone).map fun e =>
        let c := e.toCharge g.year priced x
        { c with statute := c.statute ++ "; Read officialgazette Law5/2026 articles3/6 andcover:4MVR/stick+30%from2July2026; otherHS24goods200%, nicotinegum/patch0%separatescopeuncomputed. Prior8MVR/50% retained: carried forward, 2026 unverified, original2024amendment unread. Read officialmvlaw31/79consolidation1184 article6: insuredCIF/uninsuredC-and-F value; publicconsolidationends2000, laterbaseamendments unread. " ++
          (if declared >= 0 then "Declaredconsumption.customsValue used asstatutoryimportvalue; classification/import/reliefs assumed." else "No declaredcustomsValue: inheritedretailamountproxy retained, carried forward, 2026 unverified; thisamountisnotverifiedcustomsduty.") }

def tobaccoFamily26 : Family :=
  { MvGlobal.Z2Excise1.family26 with run := fun _ g _ => tobaccoCharges26 g }

def tobaccoNotes26 (g : CanonGlobal) : List String :=
  MvGlobal.Z2Excise1.notes26 g ++
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["2026tobaccoimportduty: Law5/2026chapter24rates/from2Julyread; declaredconsumption.customsValue isinsuredCIF or uninsuredC-and-F perheldarticle6. Withoutthatvalue, retailproxy carried forward, 2026 unverified. Publicprincipalconsolidationends2000; laterbaseamendments, original2024rate andHSclassification/reliefs unread. Bidi/heatedsticks/nicotinereplacementseparatescopeuncomputed."] else [])

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MvGlobal.model.families.filter fun f => ["5111 Goods and services tax (two periods)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Goods and services tax (two periods)" => .replace ((MvGlobal.model.families.filter (·.name == "5111 Goods and services tax (two periods)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (administration), Export-Import Act amendment 5/2026 (tobacco), Pension Act amendment 4/2026, Zakat Act 27 ..." } })
  | "1200 corporate income tax and withholding" =>
    .same "Maldives Government Gazette laws list (gazette.gov.mv, Law 1/2025-29/2025 and 1/2026-20/2026, numbering complete): company rates not amended; Law 11/2026 (31.8.2026) adds art. 27 (n), (r) (s. 55 (b) final for a non-resident with a PE), Law 18/2026 (interest limitation) applies from 1.1.2027; Income Tax Act s. 55 (a) rates (rent, royalty, interest, dividends, technical fees 10 %) unchanged in 2026 (Law 11/2026 amends s. 55 (b) only); s. 55 (b) withholding on payments to non-resident contractors 5 -> 10 % from 31.8.2026 (Law 11/2026 s. 2): not modelled, no payment kind for contracts"
  | "5121 Import duty on tobacco (Z2)" => .replace [tobaccoFamily26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (administration), Export-Import Act amendment 5/2026 (tobacco), Pension Act amendment 4/2026, Zakat Act 27/2025, Tourism Act amendments 2/2025 and 26/2025; none creates a payroll, property, wealth, inherita ...",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." },
               { oecd := .propertyRecurrent, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." },
               { oecd := .wealth, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." },
               { oecd := .estate, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." },
               { oecd := .transactions, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." },
               { oecd := .sscEmployer, why := "Tax laws among them: Income Tax Act amendments 11/2026 (31.8.2026) and 18/2026 (from 1.1.2027), GST Act amendments 10/2026 and 19/2026, Tax Administration Act amendments 15/2026 and 20/2026 (admin ..." }],
    notes := ["MV 2026: kernel 2.10.0 dated model; family statuses in MvGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => tobaccoNotes26 g ++ [] ++ droppedNotes args g ++ (if g.entity == .company then ["1200 ITA s. 55 (b): withholding on payments to non-resident contractors is charged on company.paymentsAbroad records of kind contractor (5 % to 30.8.2026, 10 % from 31.8.2026 by the record's date; no date: 10 %); s. 27 (the withheld amount as the final tax of a non-resident with a permanent establishment) not modelled"] else []) }

/-- Income Tax Act (Law 25/2019) s. 55 (b): tax withheld from payments to non-resident contractors, 5 % of the gross
payment; Law 11/2026 s. 2 (in force 31.8.2026): 10 %. Read from `company.paymentsAbroad` records whose `kind` is
`contractor`; the record's `date` picks the rate (no date: the rate in force at the end of 2026). -/
def contractorFamily26 : Family :=
  { name := "1200 withholding on payments to non-resident contractors (ITA s. 55 (b))", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let company := (g.raw.getObjVal? "company").toOption.getD Lean.Json.null
      ((arrField company "paymentsAbroad").toList.zipIdx.filter fun (r, _) => strField r "kind" == "contractor").map
        fun (r, i) =>
          let d := strField r "date"
          let bp : Int := if d != "" && d < "2026-08-31" then 500 else 1000
          charge .cit "Withholding tax on payments to non-resident contractors" (intField r "amount") id
            (fun b => (if b > 0 then b else 0) * bp / 10000)
            (event := s!"payment {i + 1} (contractor)") (bearer := .withheld)
            (statute := "Income Tax Act (Law 25/2019) s. 55 (b): 5 % of the gross payment; Law 11/2026 s. 2: 10 % from 31.8.2026") }

def model : GlobalModel :=
  { MvGlobal.model.forYear plan with
    families := (MvGlobal.model.forYear plan).families ++ [contractorFamily26] }

#guard (MvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MvGlobal.Y2026

namespace MvGlobal
open TaxKernel TaxKernel.Global

/-- MV with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MvGlobal
