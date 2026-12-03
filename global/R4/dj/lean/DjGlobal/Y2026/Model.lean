import DjGlobal.Model
import TaxKernel.Global2

/-!
# DJ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la valeur ajoutée | carried (unread): current general CGI187 unresolved. |
| 1200 Impôt sur les bénéfices professionnels (sociétés) | same: profit and withholding figures carried; 2026 amendment chain not fully consolidated|
| 4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %) | same: Contribution fonciere (CGI arts. 137-144) not amended. |
| 4400 Droit d’enregistrement on sales of immovables (3 %) | same: CGI art. 499 as amended by Loi 2018-005/AN/18 art. 3: 3 %; art. 500 repealed by art. 4; LF2026 read, no new ordinary rate|
-/

namespace DjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DjGlobal.model.families.filter fun f => ["5111 Taxe sur la valeur ajoutée", "1200 Impôt sur les bénéfices professionnels (sociétés)", "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)", "4400 Droit d’enregistrement on sales of immovables (3 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée" => .replace ((DjGlobal.model.families.filter (·.name == "5111 Taxe sur la valeur ajoutée")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: general rate carried; current CGI187 unresolved." } })
  | "1200 Impôt sur les bénéfices professionnels (sociétés)" => .replace ((DjGlobal.model.families.filter (·.name == "1200 Impôt sur les bénéfices professionnels (sociétés)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: profit and withholding figures carried; 2026 amendment chain not fully consolidated" } })
  | "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Contribution fonciere (CGI arts. 137-144) not amended." } })
  | "4400 Droit d’enregistrement on sales of immovables (3 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4400 Droit d’enregistrement on sales of immovables (3 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CGI art. 499 as amended by Loi 2018-005/AN/18 art. 3: 3 %; art. 500 repealed by art. 4; LF2026 read, no new ordinary rate" } })
  | "2200 CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)" => .same "same: Arrêté n° 2015-605/PR/MTRA art. 1 (400.000 FDJ/mois cap on non-pension branches; pension uncapped) and Décret n° 2020-208/PR/MTRA art. 4 (employer 4 % retraite + 11,7 % capped branches); LFR 2025 (Loi 189/AN/25) and LF 2026 (Loi 203/AN/25, JO 31/12/2025) read, unchanged"
  | "1100 Impôt sur les bénéfices professionnels (personnes physiques)" => .same "same: CGI art. 18, 19, 56 (25 % of the net taxable profit); LF 2026 (Loi 203/AN/25) and LFR 2025 (Loi 189/AN/25), read in full for this plan, do not amend them"
  | "4100 Contribution foncière sur les propriétés bâties (rents stated as rentalIncome)" => .same "same: CGI arts. 137-144 not amended (as for the asset family)"
  | "1100 Impôt sur les revenus des valeurs mobilières (dividends received)" => .same "2026 rule itself: CGI art. 90F-90L, art. 90G as restored by Loi 189/AN/25 art. 7 and kept by Loi 203/AN/25 Title II"
  | "1100 Impôt sur les plus-values (titres sociaux)" => .same "same: CGI arts. 63-68 with LF 2016 arts. 10-11 and LF 2022 art. 16 (10 %); kept by Loi 203/AN/25 Title II"
  | "4300 Droits d'enregistrement on gifts inter vivos and transfers on death (2 %)" => .same "same: CGI art. 491 (2 %); LF 2026 (Loi 203/AN/25) and LFR 2025 (Loi 189/AN/25) do not amend it"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi 203/AN/25/9eme L, 31.12.2025) read in full: direct taxation keeps the LFR 2025 measures, indirect taxation changes only the customs code (procedure, advance rulings, AML; live animals exempt from customs and excise, art. 10); LFR 2025 (Loi 189/AN/25/9eme L, 27.11.2025) read: keeps LF 2025 arts. 6-30 except a new 0,2 % tax on outgoing international transfers and the IRVM on distributed dividends. No provision of this entry is amended for 2026. ITS not amended. | earlier: not read. Unlock: Loi de finances 2026 (Djibouti)",
    families := familyYear,
    absent := [],
    notes := ["DJ 2026: kernel 2.10.0 dated model; family statuses in DjGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => DjGlobal.consumptionNotes g ++ DjGlobal.corporateNotes g ++ DjGlobal.propertyNotes g ++ droppedNotes args g }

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
