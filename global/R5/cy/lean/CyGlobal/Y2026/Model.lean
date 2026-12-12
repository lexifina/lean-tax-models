import CyGlobal.Model
import CyGlobal.Y2026.Families
import CyGlobal.Y2026.Consumption
import CyGlobal.Y2026.Gratuity
import CyGlobal.Y2026.Req77HomeLoan14B
import CyGlobal.Y2026.Req81Ev14B

/-!
# Cyprus: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cy.json` (Laws 244(I)/2025 and 245(I)/2025; a reviewer file, errata 2026-11-22 checked). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cy_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: 2026 scale (para 1 (γ)), SDC dividends 5 % (copy CYTax26, build/b3/cy_patch26.py) | `Y2026.PitLine` |
| 1200 corporate | changed: 15 %; withholding C | `Y2026.Families` |
| 1100 SDC, CGT | changed: SDC dividends 5 %; SDC interest/rent and CGT C | `Y2026.Families` |
| VAT + excise, employer, stamp duty | unknown |
-/

namespace CyGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 εταιρικός φόρος" => .replace CyGlobal.Y2026.families26
  | "1100 έκτακτη εισφορά για την άμυνα, φόρος κεφαλαιουχικών κερδών" => .replace CyGlobal.Y2026.capitalFamilies26
  | "2200 εισφορές εργοδότη" => .replace [CyGlobal.Y2026.social26]
  | "5111 ΦΠΑ, 5121 ειδικοί φόροι κατανάλωσης" => .replace [CyGlobal.Y2026.Consumption.consumption26]
  | "4400 χαρτόσημο" =>
    -- Law 239(I)/2025 repeals the Stamp Duty Laws 1963-2025 for documents signed from 1 January 2026 (Tax Department
    -- announcement; KPMG TaxNewsFlash, January 2026): no stamp duty on a 2026 contract.
    .replace []
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => CyGlobal.Y2026.pitLine26 args c.raw) CyGlobal.Y2026.evidence,
    families := familyYear,
    extra := [CyGlobal.Y2026.Gratuity.family, CyGlobal.Y2026.Req77HomeLoan14B.family, CyGlobal.Y2026.Req81Ev14B.family, CyGlobal.landRegistryFees],
    absent := [{ oecd := .propertyRecurrent, why := "Immovable property tax abolished from 1 January 2017 (Immovable Property Tax (Amendment) Law 2017); municipal and sewerage charges are fees" }],
    notes := ["Stamp duty: repealed from 1 January 2026 (Law 239(I)/2025)", "Cyprus 2026: kernel 2.10.0 dated model; family statuses in CyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CyGlobal.Y2026.unsupported26 g ++ CyGlobal.socialUnsupported g ++ CyGlobal.Y2026.Consumption.unsupported26 g ++ CyGlobal.Y2026.Gratuity.unsupported g ++ CyGlobal.Y2026.Req77HomeLoan14B.unsupported g ++ CyGlobal.Y2026.Req81Ev14B.unsupported g }

def model : GlobalModel := CyGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CyGlobal.Y2026

namespace CyGlobal
open TaxKernel TaxKernel.Global

/-- Cyprus with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CyGlobal
