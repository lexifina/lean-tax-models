import BnGlobal.Model

/-!
# Brunei Darussalam: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | none (Brunei levies no personal income tax) |
| 5121 Excise duties | same: no amendment after 17.5.2023 on customs.gov.bn |
| 1200 corporate income tax and withholding | unknown (incomplete) |
-/

namespace BnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BnGlobal.model.families.filter fun f => ["5121 Excise duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties" => .replace ((BnGlobal.model.families.filter (·.name == "5121 Excise duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding tax on non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: customs.gov.bn media library (searches excise/duties/tariff/order/amendment/tobacco; uploads re-posted 3-4.2026) holds no duty amendment after the 17.5.2023 release (bn 1): cigarettes $0.25 per stick, beer $30 per decalitre" } })
  | "1200 corporate income tax and withholding" =>
    .same "PwC corporate significant developments (last reviewed 03 August 2026) lists no change to the corporate income tax rate for 2025-26; company income tax 18,5 % as in the 2025 mod ...; PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), withholding taxes: non-residents 2.5 % on loan interest, 10 % on ro ..."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "bn pit (B): the NRS Act Cap. 273 Revised Edition 2024 s. 10(2) (8.5 % employee) is the edition TAP lists as current on 23.11.2026 (2026 revised editions listed for the Employee Trust and SCP acts); the Income Tax Act Schedule 2 individual rates remain empty as in the 2025 model (not re-read); no later NRS amendment seen; the 1.x (BnTax) has no year branch",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), corporate other taxes: the only employer contribution is the TAP National Retirement Sc ..." }, { oecd := .vat, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual and corporate other taxes: \"Brunei does not impose VAT or sales tax.\"." }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), corporate other taxes, payroll taxes: \"Brunei does not impose personal income tax on in ..." }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual other taxes: \"There are no net wealth/worth taxes in Brunei.\"." }, { oecd := .estate, why := "PwC Worldwide Tax Summaries brunei-darussalam, last reviewed 3 August 2026 (research/src/bn/r14/pwc_*.html), individual other taxes: \"There are no inheritance, estate, or gift taxes in Brunei.\" Gr ..." }],
    notes := ["Brunei Darussalam 2026: kernel 2.10.0 dated model; family statuses in BnGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := BnGlobal.model.forYear plan

#guard (BnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BnGlobal.Y2026

namespace BnGlobal
open TaxKernel TaxKernel.Global

/-- Brunei Darussalam with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BnGlobal
