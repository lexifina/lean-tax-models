import TaxKernel.Global2
import FmGlobal.Model

/-!
# Micronesia (Federated States of): tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 5120 FSM national import duties | same: s. 221 unamended through the 23rd Congress |
| all other families | unknown (incomplete) |
-/

namespace FmGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((FmGlobal.model.families.filter fun f => ["5120 FSM national import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["No withholding on payments abroad (FSMC Title 54)", "Tax on gross revenues (§ 141)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5120 FSM national import duties" => .replace ((FmGlobal.model.families.filter (·.name == "5120 FSM national import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["No withholding on payments abroad (FSMC Title 54)", "Tax on gross revenues (§ 141)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: FSM LIS 'Amendments' table lists Title 54 amendments through the 23rd Congress (P.L. 23-23, 23-31): s. 221 last touched by P.L. 13-60; 24th-Congress laws (2025-27) not in the table; P.L. 22-135 (new chapter 10 of Title 54) not read (fm 2)" } })
  | "2200 employer social contributions" =>
    .same "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. 24-136, saved research/src/fm/r9/pl_ ..."
  | "1200 corporate income tax and withholding" =>
    .same "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. (hand tie)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective from January 2025 to 27.10.2026 (P.L. 23-74.. 23-167 and 24-01 .. 24-136, saved research/src/fm/r9/pl_2025_26.tsv) are 150 appropriation or allottee changes and amendments of titles 3, 6, 9, 10, 24, 41, ...",
    families := familyYear,
    absent := [{ oecd := .vat, why := "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective fr ..." }, { oecd := .transactions, why := "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective fr ..." }, { oecd := .transactions, why := "Complete list screen: the Congress of the FSM public-law tables of the 23rd and 24th Congresses give every national law with its effective date and full title; the 162 laws effective fr ..." }, { oecd := .payroll, why := "not levied in 2026: micronesia-law catalogue (134 public laws, to 2026-10-27; 29 tax-tagged): the 2025-26 tax-tagged laws are appropriations and amendments of earlier appropriation laws (PL 23-152 ..." }, { oecd := .wealth, why := "not levied in 2026: micronesia-law catalogue (134 public laws, to 2026-10-27; 29 tax-tagged): the 2025-26 tax-tagged laws are appropriations and amendments of earlier appropriation laws (PL 23-152 ..." }, { oecd := .estate, why := "not levied in 2026: micronesia-law catalogue (134 public laws, to 2026-10-27; 29 tax-tagged): the 2025-26 tax-tagged laws are appropriations and amendments of earlier appropriation laws (PL 23-152 ..." }],
    notes := ["Micronesia (Federated States of) 2026: kernel 2.10.0 dated model; family statuses in FmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := FmGlobal.model.forYear plan

#guard (FmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end FmGlobal.Y2026

namespace FmGlobal
open TaxKernel TaxKernel.Global

/-- Micronesia (Federated States of) with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end FmGlobal
