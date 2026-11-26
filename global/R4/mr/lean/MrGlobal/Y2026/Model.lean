import MrGlobal.Model
import MrGlobal.Y2026.Consumption

/-!
# MR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 1200 Impôt sur les sociétés | same: IS (CGI art. 51) not amended.; Non-resident withholding (arts. 132-133) and IRCM (art. 126) not amended. (buil |
| 4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses) | same: Gift registration (arts. 313, 325) not amended in 2026. |
| 5200 Patente (general tariff by the previous year's turnover) | same: Patente (arts. 187-188) not amended. |
| 5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower) | same: TVM (arts. 138, 140) not amended in LF 2026. |
| 1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %) | same: IRCM 10 % (art. 126) not amended. |
| 1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %) | same: IRCM 10 % on interest not amended. |
| 1100 Impôt sur les revenus fonciers (10 % of rents due) | same: IRF 10 % (arts. 102, 105) not amended. |
| 3000 Taxe d'apprentissage (0,60 % of wages) | same: Taxe d apprentissage 0,60 % (arts. 152-153) not amended. |
| 2200 CNSS employer contributions 13 % and occupational medicine (ONMT) 2 % (up to 70 000 MRU a month) | same: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Lo |
| 2200 CNAM health insurance, employer contribution (5 %, whole wage) | same: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Lo |
| 4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %) | same: Art. 313 as rewritten by LF 2025: transfers of immovables 2 % (1 % abroad), unchanged in 2026|
| local taxes at the municipality's rate | same: Contribution fonciere (arts. 159-165) not amended. |
-/

namespace MrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MrGlobal.model.families.filter fun f => ["1200 Impôt sur les sociétés", "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)", "5200 Patente (general tariff by the previous year's turnover)", "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)", "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)", "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)", "1100 Impôt sur les revenus fonciers (10 % of rents due)", "3000 Taxe d'apprentissage (0,60 % of wages)", "2200 CNSS employer contributions 13 % and occupational medicine (ONMT) 2 % (up to 70 000 MRU a month)", "2200 CNAM health insurance, employer contribution (5 %, whole wage)", "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)", "local taxes at the municipality's rate"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur les sociétés" => .replace ((MrGlobal.model.families.filter (·.name == "1200 Impôt sur les sociétés")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IS (CGI art. 51) not amended.; Non-resident withholding (arts. 132-133) and IRCM (art. 126) not amended." } })
  | "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)" => .replace ((MrGlobal.model.families.filter (·.name == "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Gift registration (arts. 313, 325) not amended in 2026." } })
  | "5200 Patente (general tariff by the previous year's turnover)" => .replace ((MrGlobal.model.families.filter (·.name == "5200 Patente (general tariff by the previous year's turnover)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Patente (arts. 187-188) not amended." } })
  | "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)" => .replace ((MrGlobal.model.families.filter (·.name == "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: TVM (arts. 138, 140) not amended in LF 2026." } })
  | "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRCM 10 % (art. 126) not amended." } })
  | "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRCM 10 % on interest not amended." } })
  | "1100 Impôt sur les revenus fonciers (10 % of rents due)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur les revenus fonciers (10 % of rents due)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRF 10 % (arts. 102, 105) not amended." } })
  | "3000 Taxe d'apprentissage (0,60 % of wages)" => .replace ((MrGlobal.model.families.filter (·.name == "3000 Taxe d'apprentissage (0,60 % of wages)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Taxe d apprentissage 0,60 % (arts. 152-153) not amended." } })
  | "2200 CNSS employer contributions 13 % and occupational medicine (ONMT) 2 % (up to 70 000 MRU a month)" => .replace ((MrGlobal.model.families.filter (·.name == "2200 CNSS employer contributions 13 % and occupational medicine (ONMT) 2 % (up to 70 000 MRU a month)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE" } })
  | "2200 CNAM health insurance, employer contribution (5 %, whole wage)" => .replace ((MrGlobal.model.families.filter (·.name == "2200 CNAM health insurance, employer contribution (5 %, whole wage)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE" } })
  | "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)" => .replace ((MrGlobal.model.families.filter (·.name == "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Art. 313 as rewritten by LF 2025: transfers of immovables 2 % (1 % abroad), unchanged in 2026" } })
  | "local taxes at the municipality's rate" => .replace ((MrGlobal.model.families.filter (·.name == "local taxes at the municipality's rate")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Contribution fonciere (arts. 159-165) not amended." } })
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE; art. 3.2 customs and petroleum excise); the other laws are ratifications, codes (investment 2025-006, customs 2026-015) and statutes. The LFR 2025 (Loi 2025-040 of 21.8.2025, cited by LF 2026) is not among the listed issues and was not read. TVA 16 % (art. 230) unchanged. LF 2026 art. 3.2.5: import of utility (non-smart) phones 85.17.14 at 0 % VAT, smartphones 16 %. NOT BUILDABLE: no phone purchase kind. New TTE 0,1 % on e-payments/transfers and TOF 16 % / 20 % (art. 278) are outside this entry. | earlier: not read. Unlock: Loi de finances 2026 (Mauritania) VAT .same (16 %); utility phones at 0 % not buildable: listed"
  | "5121 Taxe de consommation" =>
    .replace [MrGlobal.Y2026.excise26]
  | "4400 Droit de timbre (Z1)" => .same "Loi 2019-018 CGI text (research src mr/rs/cgi2019.txt; amounts in new ouguiya) arts. 350-409 read, plus the LF 2025 (Loi 2025-001, JO 1574 bis) amendment of art. 362 (research src mr/r8/jo). Mauritania has only the dimension stamp (art. 364), the bill-of-lading stamp (arts. 365-366) and document-issue stamps: no stamp on receipts, cheques, bills (art. 363 2: bills and negotiable instruments are outside the dimension stamp) or leases in this text. LF 2025 art. 362 (nouveau): acts registered free of charge leave the dimension stamp and requests to national competitions are added; the per-sheet tariff of art. 364 is unchanged. LF 2026 (Loi 2026-001) amends no stamp article (R8). the 2019 base text was not re-read against LF 2020-2024."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE; art. 3.2 customs and petroleum excise); the other laws are ratifications, codes (investment 2025-006, customs 2026-015) and statutes. The LFR 2025 (Loi 2025-040 of 21.8.2025, cited by LF 2026) is not among the listed issues and was not read. ITS and IRCM not amended in LF 2025 or LF 2026. | earlier: not read. Unlock: Loi de finances 2026 (Mauritania)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and ... (apply_same)" }],
    notes := ["MR 2026: kernel 2.10.0 dated model; family statuses in MrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => MrGlobal.Z1Records5.notes26 g ++ [] ++ droppedNotes args g ++ (MrGlobal.Y2026.notes26 g) }

def model : GlobalModel := MrGlobal.model.forYear plan

#guard (MrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MrGlobal.Y2026

namespace MrGlobal
open TaxKernel TaxKernel.Global

/-- MR with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MrGlobal
