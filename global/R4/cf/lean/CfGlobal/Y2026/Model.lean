import TaxKernel.Global2
import CfGlobal.Model

/-!
# CF: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Generated (adapted)


| 2025 family | 2026 |
|---|---|

-/

namespace CfGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CfGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["IRPP on income from movable capital, dividends (15 % of gross)", "IRPP on income from movable capital, interest on claims, deposits and current accounts (15 %)", "Contribution foncière des propriétés bâties (15 % of rental value less 40 %, at least 30 000 F; main home exempt)", "Contribution foncière des propriétés non bâties (27,5 % of 12 % of market value in urban centres)", "Droit d'enregistrement, mutations d'immeubles bâtis (7,5 %)", "Droit d'enregistrement, mutations d'immeubles urbains non bâtis (6 %)", "Taxe sur la valeur ajoutée", "Taxe de circulation des véhicules à moteur (by fiscal horsepower)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"
set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 Droit de timbre (W1)" => .replace [CfGlobal.K4Records4.family26]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Read held officialMinistryLF2026 Loi25/015: generalcontinuation ofprior taxlaws; fiscalarts9-17 readinfull (CGI135bis financialstatements/visa andcustomsexemption payment/refund procedures). No wageIRPPtable amendment there. Existing2025wageIRPPrule retained under2026continuation; underlyingpre2025consolidation limits andemployeeCNSS remainexplicitunverified.",
    families := familyYear,
    absent := [],
    notes := ["CF 2026: kernel 2.10.0 dated model; family statuses in CfGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => CfGlobal.K4Records4.notes26 g ++ [] ++ droppedNotes args g ++ ([]) ++ CfGlobal.propertyNotes g ++ CfGlobal.vatScopeNotes g ++ CfGlobal.transfersNotes g ++ CfGlobal.exciseScopeNotes g ++ CfGlobal.corporateNotes g ++ CfGlobal.otherNotes g ++ CfGlobal.socialNotes g }

def model : GlobalModel := CfGlobal.model.forYear plan

#guard (CfGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CfGlobal.Y2026

namespace CfGlobal
open TaxKernel TaxKernel.Global

/-- CF with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CfGlobal
