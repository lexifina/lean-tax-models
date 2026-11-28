import HtGlobal.Model
import HtGlobal.Y2027.Corporate
import HtGlobal.Y2027.CodeFiscal
import TaxKernel.Global2

/-!
# Haiti: tax year 2027 (kernel 2.10.0 `GlobalModel.forYear`)



| 2025 family | 2027 |
|---|---|
| PIT | unchanged vs the 1.x model (Code fiscal 2026 art. 132) | DGI |
| IS | unchanged 30 % (art. 137) | DGI |
| stacked gains | unknown (withStack) | |
-/

namespace HtGlobal.Y2027
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur les sociétés" => .replace HtGlobal.Y2027.Corporate.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2027,
    -- 2025 fix (2026-11-22): the 2025 base is now the 2005 barème (Pit.country25); key 2027 keeps the 1.x model
    pit := .line (fun args c => (HtTax.country.computeWith args c).toJson) "Code fiscal (Décret, Le Moniteur Spécial 48-A, 30.9.2026; DGI PDF) art. 132 barème 0 / 12 / 18 / 25 / 30 % on 360 000 / 540 000 / 1 080 000 / 2 160 000 gourdes and art. 243 CAS 1 %, in force 1.10.2026 (art. 540): the 1.x model is this text (fiscal year 2026-27, A; C3)",
    families := familyYear,
    extra := HtGlobal.Y2027.CodeFiscal.families,
    absent := [{ oecd := .wealth, why := "Not levied: the Code fiscal 2026 (Le Moniteur Special 48-A, 30.9.2026, in force 1.10.2026; Livre I, the complete code of State and communal taxes; art. 543 repeals all contrary texts) has no tax on net wealth" }],
    notes := ["Haiti 2027: kernel 2.10.0 dated model; family statuses in HtGlobal/Y2027/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => HtGlobal.Y2027.Corporate.unsupported27 g ++ HtGlobal.Y2027.CodeFiscal.notes27 g }

def model : GlobalModel := HtGlobal.model.forYear plan

#guard (HtGlobal.model.families.filter plan.isUnknown).map (·.name) == ["5111 TCA", "1100 capital income and gains stacked on the 1.x model"]
#guard model.year == "2027"
--: the Code fiscal 2026 payroll tax, CFPB and transfer duties are new families of this key
#guard (plan.extra.map (·.name)) == ["3000 Taxe sur la masse salariale (Code fiscal 2026)", "4100/4400 CFPB and transfer duties (Code fiscal 2026)"]

end HtGlobal.Y2027
