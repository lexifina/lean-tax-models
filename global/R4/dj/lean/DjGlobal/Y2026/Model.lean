import DjGlobal.Model
import TaxKernel.Global2

/-!
# DJ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la valeur ajoutée | same: TVA (10 %) not amended. |
| 1200 Impôt sur les bénéfices professionnels (sociétés) | same: IBP 25 % and IMF not amended.; Non-resident withholding (CGI arts. 70-75) not amended|
| 4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %) | same: Contribution fonciere (CGI arts. 137-144) not amended. |
| 4400 Droit d'enregistrement on sales of immovables (10 %) | same: Registration of sales of immovables (CGI arts. 499-500) not amended|
-/

namespace DjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DjGlobal.model.families.filter fun f => ["5111 Taxe sur la valeur ajoutée", "1200 Impôt sur les bénéfices professionnels (sociétés)", "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)", "4400 Droit d'enregistrement on sales of immovables (10 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée" => .replace ((DjGlobal.model.families.filter (·.name == "5111 Taxe sur la valeur ajoutée")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: TVA (10 %) not amended." } })
  | "1200 Impôt sur les bénéfices professionnels (sociétés)" => .replace ((DjGlobal.model.families.filter (·.name == "1200 Impôt sur les bénéfices professionnels (sociétés)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IBP 25 % and IMF not amended.; Non-resident withholding (CGI arts. 70-75) not amended" } })
  | "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Contribution fonciere (CGI arts. 137-144) not amended." } })
  | "4400 Droit d'enregistrement on sales of immovables (10 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4400 Droit d'enregistrement on sales of immovables (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Registration of sales of immovables (CGI arts. 499-500) not amended" } })
  | "2200 CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi 203/AN/25/9eme L, 31.12.2025) read in full: direct taxation keeps the LFR 2025 measures, indirect taxation changes only the customs code (procedure, advance rulings, AML; live animals exempt from customs and excise, art. 10); LFR 2025 (Loi 189/AN/25/9eme L, 27.11.2025) read: keeps LF 2025 arts. 6-30 except a new 0,2 % tax on outgoing international transfers and the IRVM on distributed dividends. No provision of this entry is amended for 2026. ITS not amended. | earlier: not read. Unlock: Loi de finances 2026 (Djibouti)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "LF 2026 (Loi 203/AN/25/9eme L, 31.12.2025) read in full: direct taxation keeps the LFR 2025 measures, indirect taxation changes only the customs code (procedure, advance rulings, AML; live animals ... (apply_same)" }],
    notes := ["DJ 2026: kernel 2.10.0 dated model; family statuses in DjGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := DjGlobal.model.forYear plan

#guard (DjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end DjGlobal.Y2026

namespace DjGlobal
open TaxKernel TaxKernel.Global

/-- DJ with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end DjGlobal
