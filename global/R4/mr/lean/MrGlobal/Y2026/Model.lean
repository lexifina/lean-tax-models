import MrGlobal.Model
import MrGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# MR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mr.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1200 Impôt sur les sociétés | same (B): IS (CGI art. 51) not amended.; Non-resident withholding (arts. 132-133) and IRCM (art. 126) not amended. (Reviewer R8; buil |
| 4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses) | same (B): Gift registration (arts. 313, 325) not amended in 2026. (Reviewer R8; builder B9, B) |
| 5200 Patente (general tariff by the previous year's turnover) | same (B): Patente (arts. 187-188) not amended. (Reviewer R8; builder B9, B) |
| 5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower) | same (B): TVM (arts. 138, 140) not amended in LF 2026. (Reviewer R8; builder B9, B) |
| 1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %) | same (B): IRCM 10 % (art. 126) not amended. (Reviewer R8; builder B9, B) |
| 1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %) | same (B): IRCM 10 % on interest not amended. (Reviewer R8; builder B9, B) |
| 1100 Impôt sur les revenus fonciers (10 % of rents due) | same (B): IRF 10 % (arts. 102, 105) not amended. (Reviewer R8; builder B9, B) |
| 3000 Taxe d'apprentissage (0,60 % of wages) | same (B): Taxe d apprentissage 0,60 % (arts. 152-153) not amended. (Reviewer R8; builder B9, B) |
| 2200 Cotisations patronales CNSS et ONMT | same (B): Décret 2021-186 arts. 1-3 and Décret 2020-039 arts. 1-2, ceiling in force since 2021. |
| 2200 CNAM health insurance, employer contribution (5 %, whole wage) | same (B): complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Lo |
| 4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %) | same (B): Art. 313 as rewritten by LF 2025: transfers of immovables 2 % (1 % abroad), unchanged in 2026; (Reviewer R8; builder B9, B) |
| local taxes at the municipality's rate | same (B): Contribution fonciere (arts. 159-165) not amended. (Reviewer R8; builder B9, B) |
-/

namespace MrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MrGlobal.model.families.filter fun f => ["1200 Impôt sur les sociétés", "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)", "5200 Patente (general tariff by the previous year's turnover)", "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)", "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)", "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)", "1100 Impôt sur les revenus fonciers (10 % of rents due)", "3000 Taxe d'apprentissage (0,60 % of wages)", "2200 Cotisations patronales CNSS et ONMT", "2200 CNAM health insurance, employer contribution (5 %, whole wage)", "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)", "local taxes at the municipality's rate"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur les sociétés" => .replace ((MrGlobal.model.families.filter (·.name == "1200 Impôt sur les sociétés")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IS (CGI art. 51) not amended.; Non-resident withholding (arts. 132-133) and IRCM (art. 126) not amended. (Reviewer R8; builder B9, B)" } })
  | "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)" => .replace ((MrGlobal.model.families.filter (·.name == "4300 Droits d'enregistrement sur les donations entre vifs (2 % as for sales of immovables; free in the direct line and between spouses)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Gift registration (arts. 313, 325) not amended in 2026. (Reviewer R8; builder B9, B)" } })
  | "5200 Patente (general tariff by the previous year's turnover)" => .replace ((MrGlobal.model.families.filter (·.name == "5200 Patente (general tariff by the previous year's turnover)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Patente (arts. 187-188) not amended. (Reviewer R8; builder B9, B)" } })
  | "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)" => .replace ((MrGlobal.model.families.filter (·.name == "5200 Taxe sur les véhicules à moteur (personal-use vehicles by fiscal horsepower)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: TVM (arts. 138, 140) not amended in LF 2026. (Reviewer R8; builder B9, B)" } })
  | "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur le revenu des capitaux mobiliers, dividends (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRCM 10 % (art. 126) not amended. (Reviewer R8; builder B9, B)" } })
  | "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur le revenu des capitaux mobiliers, interest on claims and deposits (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRCM 10 % on interest not amended. (Reviewer R8; builder B9, B)" } })
  | "1100 Impôt sur les revenus fonciers (10 % of rents due)" => .replace ((MrGlobal.model.families.filter (·.name == "1100 Impôt sur les revenus fonciers (10 % of rents due)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRF 10 % (arts. 102, 105) not amended. (Reviewer R8; builder B9, B)" } })
  | "3000 Taxe d'apprentissage (0,60 % of wages)" => .replace ((MrGlobal.model.families.filter (·.name == "3000 Taxe d'apprentissage (0,60 % of wages)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Taxe d apprentissage 0,60 % (arts. 152-153) not amended. (Reviewer R8; builder B9, B)" } })
  | "2200 Cotisations patronales CNSS et ONMT" => .replace ((MrGlobal.model.families.filter (·.name == "2200 Cotisations patronales CNSS et ONMT")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Décret 2021-186 arts. 1-3 et Décret 2020-039 arts. 1-2" } })
  | "2200 CNAM health insurance, employer contribution (5 %, whole wage)" => .replace ((MrGlobal.model.families.filter (·.name == "2200 CNAM health insurance, employer contribution (5 %, whole wage)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE; (Reviewer R8; builder B9, B)" } })
  | "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)" => .replace ((MrGlobal.model.families.filter (·.name == "4400 Droit d'enregistrement, mutations d'immeubles à titre onéreux (2 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Art. 313 as rewritten by LF 2025: transfers of immovables 2 % (1 % abroad), unchanged in 2026; (Reviewer R8; builder B9, B)" } })
  | "local taxes at the municipality's rate" => .replace ((MrGlobal.model.families.filter (·.name == "local taxes at the municipality's rate")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Contribution fonciere (arts. 159-165) not amended. (Reviewer R8; builder B9, B)" } })
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "Reviewer R8: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE; art. 3.2 customs and petroleum excise); the other laws are ratifications, codes (investment 2025-006, customs 2026-015) and statutes. The LFR 2025 (Loi 2025-040 of 21.8.2025, cited by LF 2026) is not among the listed issues and was not read. Grade B. TVA 16 % (art. 230) unchanged. LF 2026 art. 3.2.5: import of utility (non-smart) phones 85.17.14 at 0 % VAT, smartphones 16 %. NOT BUILDABLE: no phone purchase kind. New TTE 0,1 % on e-payments/transfers and TOF 16 % / 20 % (art. 278) are outside this entry. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Mauritania) VAT .same (16 %); utility phones at 0 % not buildable: listed (reviewer R8; builder B9, B)"
  | "5121 Taxe de consommation" =>
    .replace [MrGlobal.Y2026.excise26]
  | "4400 Droit de timbre (reviewer Z1)" => .same "Official Ministry CGI, March 2023 (LFI 2020 wording), arts. 364-366; SHA-256 2972be620009381468a05ee21295c8b5b01cdebc15e4a7692c1fcdf861edd71f. LF 2025 Art. 362 changes the scope, not the rates. Initial and rectifying 2024-26 fiscal texts show no later tariff change. (reviewer Z1)"
  | _ => .unknown

/-- 2026-11-30: impôt sur les bénéfices d'affaires of individuals, CGI (Ministry edition, March 2023, held
`exchange/law/MR/mr-cgi-2023-ministry.pdf`, pp. 36-37; LF 2025 and LF 2026 rewrite other articles):
* art. 81 (1): "Le régime du forfait s'applique aux personnes physiques dont le chiffre d'affaires annuel hors taxes est
  strictement inférieur à trois millions (3.000.000) d'Ouguiya"; art. 88: the tax "est égal à 3 % du chiffre d'affaires";
* art. 77 (1): réel intermédiaire for a turnover "compris entre trois millions (3.000.000) et cinq millions (5.000.000)",
  réel normal above; art. 87 (1)-(2): "30 % du bénéfice net imposable ... ou à 2,5 % des produits imposables ... si ce
  dernier montant est supérieur au premier"; art. 87 (5): minimum 125,000 (réel normal) and 75,000 (réel intermédiaire).
Each adult's positive `selfEmployment` is the net profit; the turnover is the adult's `businessRevenue` when given (at
least the profit), else the profit itself (a business without costs). Importers (art. 81 (2)), options (arts. 79, 82)
and the transport and fuel rules (art. 87 (3)-(4)) are not inputs. -/
def bicTax (turnover profit : Int) : Int :=
  if turnover < 3000000 then turnover * 3 / 100
  else max (max (profit * 30 / 100) (turnover * 25 / 1000)) (if turnover ≤ 5000000 then 75000 else 125000)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bicTax 405000 405000 = 12150 && bicTax 67500 67500 = 2025
#guard bicTax 4000000 1000000 = 300000 && bicTax 4000000 100000 = 100000 && bicTax 3000000 0 = 75000 && bicTax 6000000 0 = 150000

def business26 : Family :=
  { name := "1100 Impôt sur les bénéfices d'affaires des personnes physiques (2026)", covers := [],
    run := fun _ g _ => if g.entity == .company then [] else
      let js := TaxKernel.K.«adults».arr g.household.raw
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, i) =>
        let rev := TaxKernel.K.«businessRevenue».int (js.getD i Lean.Json.null)
        let t := if rev > 0 then max rev a.selfEmployment else a.selfEmployment
        flatCharge .pit "Impôt sur les bénéfices d'affaires (personne physique)" (bicTax t a.selfEmployment)
          (event := s!"adult {i + 1}") (base := t)
          (statute := "CGI (Ministry edition, March 2023) arts. 77, 81, 87, 88: forfait 3 % of turnover below 3,000,000; réel 30 % of profit or 2.5 % of turnover if higher, minimum 75,000 (to 5,000,000) / 125,000; turnover = businessRevenue, else the profit") }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R8: complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and LF 2026 (Loi 2026-001, read: art. 3.1 amends only CGI art. 278 and adds the TTE; art. 3.2 customs and petroleum excise); the other laws are ratifications, codes (investment 2025-006, customs 2026-015) and statutes. The LFR 2025 (Loi 2025-040 of 21.8.2025, cited by LF 2026) is not among the listed issues and was not read. Grade B. ITS and IRCM not amended in LF 2025 or LF 2026. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Mauritania) (reviewer R8; builder B9, B)",
    families := familyYear,
    extra := [business26],
    absent := [{ oecd := .wealth, why := "complete screen of the 47 Journal officiel issues of 2025-2026 on msgg.gov.mr (n 1573 to 1616): tax acts are LF 2025 (Loi 2025-001: registration, stamp, land-registry articles 297-405 and LPF) and ... (builder B9, apply_same)" }],
    notes := ["MR 2026: kernel 2.10.0 dated model; family statuses in MrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MrGlobal.Z1Records5.notes26 g ++ [] ++ droppedNotes args g ++ (MrGlobal.Y2026.notes26 g) }

def model : GlobalModel := MrGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MrGlobal.Y2026

namespace MrGlobal
open TaxKernel TaxKernel.Global

/-- MR with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MrGlobal
