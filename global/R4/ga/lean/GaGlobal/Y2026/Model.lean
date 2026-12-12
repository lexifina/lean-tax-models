import GaGlobal.Model
import GaGlobal.Y2026.PitLine
import GaGlobal.Y2026.Families
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GA: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ga.json` (reviewer R8 rows ga pit, 0-4, 6-9, 12-14, 17-20; 15, 16 not buildable; 5 open) by builder B9. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ga_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la valeur ajoutée | changed (A): water and electricity 10 % (art. 221 nouveau) |
| 5121 droits d'accises (CGI art. 249-250), RUR (art. 366) | changed (A): art. 250 nouveau, LF 2026 from 1.1 / LFR 2026 from 17.7.2026 (Family.dated) |
| 3000 Prélèvement pour le Fonds national de l'habitat (2 % up to the CNSS ceiling) | changed (B): FNH 3 % from 17.7.2026 (art. 403 nouveau) |
| 2200 CNSS employer contributions in 2025 (family 8 %, work accidents 3 %, pensions 5 %; up to 1 500 000 F a month) | changed (B): employer 18 % (décret 0487) |
| 5200 Contribution des patentes, stated profession: architect or design office employing more than 2 persons, Libreville / Port-Gentil (tableau A, class 3, 170 000 F) | changed (B): patente 0,1 % of turnover, 150 000-10 000 000 F |
| 1200 impôt sur les sociétés | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, dividends (20 %) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, interest on claims and deposits (20 %) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 1100 Taxe spéciale immobilière sur les loyers (15 % of gross rents; nil below 200 000 F a month) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 4400 Droit d'enregistrement (ventes d'immeubles) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 4300 Droits de mutation par décès | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 4300 Droits de mutation entre vifs (donations) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 5200 Taxe sur les véhicules de luxe (passenger cars above 10 CV: 20 000 or 30 000 FCFA per CV above 10, by age) | same (A): Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi  |
| 4100 Contribution foncière unique, owner's main residence (3 % of rental value less 5 %) | unknown: not buildable (zone not an input) |
| 4100 Contribution foncière unique, other built property (15 % of rental value less 5 %) | unknown: not buildable (zone not an input) |
| 2200 CNAMGS employer contribution (private sector) | unknown (reviewer R8: no 2025-26 text found) |
-/

namespace GaGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GaGlobal.model.families.filter fun f => ["1200 impôt sur les sociétés", "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, dividends (20 %)", "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, interest on claims and deposits (20 %)", "1100 Taxe spéciale immobilière sur les loyers (15 % of gross rents; nil below 200 000 F a month)", "4400 Droit d'enregistrement (ventes d'immeubles)", "4300 Droits de mutation par décès", "4300 Droits de mutation entre vifs (donations)", "5200 Taxe sur les véhicules de luxe (passenger cars above 10 CV: 20 000 or 30 000 FCFA per CV above 10, by age)", "5111 Taxe sur la valeur ajoutée", "5121 droits d'accises (CGI art. 249-250), RUR (art. 366)", "3000 Prélèvement pour le Fonds national de l'habitat (2 % up to the CNSS ceiling)", "2200 CNSS employer contributions in 2025 (family 8 %, work accidents 3 %, pensions 5 %; up to 1 500 000 F a month)", "5200 Contribution des patentes, stated profession: architect or design office employing more than 2 persons, Libreville / Port-Gentil (tableau A, class 3, 170 000 F)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée" => .replace (([GaGlobal.Y2026.vat26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t) })
  | "5121 droits d'accises (CGI art. 249-250), RUR (art. 366)" => .replace (([GaGlobal.Y2026.excise26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t) })
  | "3000 Prélèvement pour le Fonds national de l'habitat (2 % up to the CNSS ceiling)" => .replace (([GaGlobal.Y2026.fnh26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t) })
  | "2200 CNSS employer contributions in 2025 (family 8 %, work accidents 3 %, pensions 5 %; up to 1 500 000 F a month)" => .replace (([GaGlobal.Y2026.cnss26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t) })
  | "5200 Contribution des patentes, stated profession: architect or design office employing more than 2 persons, Libreville / Port-Gentil (tableau A, class 3, 170 000 F)" => .replace (([GaGlobal.Y2026.patente26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t) })
  | "1200 impôt sur les sociétés" => .replace ((GaGlobal.model.families.filter (·.name == "1200 impôt sur les sociétés")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. IS rates and IMF not amended (LF 2026 rewrites only art. 11, deductible charges, and payment rules); no CEMAC Directive 0119/25 transposition in LF/LFR 2026. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A) Entry 3: Arts. 109, 116, 206 not amended. LFR 2026 art. 7: the OCAM tax convention ceases to apply from 1.1.2026 (common law for residents of OCAM states; not modelled). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon)" } })
  | "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, dividends (20 %)" => .replace ((GaGlobal.model.families.filter (·.name == "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, dividends (20 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. RCM 20 % (arts. 106, 109) not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, interest on claims and deposits (20 %)" => .replace ((GaGlobal.model.families.filter (·.name == "1100 IRPP — prélèvement libératoire sur revenus de capitaux mobiliers, interest on claims and deposits (20 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. Arts. 103-104, 106, 109 not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "1100 Taxe spéciale immobilière sur les loyers (15 % of gross rents; nil below 200 000 F a month)" => .replace ((GaGlobal.model.families.filter (·.name == "1100 Taxe spéciale immobilière sur les loyers (15 % of gross rents; nil below 200 000 F a month)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. TSIL 2025 arts. 384-387; LF 2026 art. 384 addresses a separate housing tax, and the resulting numbering and TSIL scope require verification. Separate IRPP rent withholding is not modelled here; LF 2026 art. 178 bis was amended by LFR 2026 art. 4; the effective transition requires verification. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "4400 Droit d'enregistrement (ventes d'immeubles)" => .replace ((GaGlobal.model.families.filter (·.name == "4400 Droit d'enregistrement (ventes d'immeubles)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. Art. 603 (6 %, +2 % in four cities) not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "4300 Droits de mutation par décès" => .replace ((GaGlobal.model.families.filter (·.name == "4300 Droits de mutation par décès")).map fun f =>
      { f with run := fun a g p =>
        let ev := TaxKernel.K.«eventDate».str g.raw
        let death := TaxKernel.K.«deathDate».str g.raw
        let r := (g.raw.setObjVal! TaxKernel.K.«eventDate».name (Lean.toJson "2025")).setObjVal! TaxKernel.K.«deathDate».name (Lean.toJson "2025")
        let g25 : CanonGlobal := { g with year := 2025, raw := r }
        let use25 := g.year == 2026 && ev.startsWith "2026" && death.startsWith "2026" && GaGlobal.completeCashMinimumEstate25 g25
        ((f.run a (if use25 then g25 else g) p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch =>
          { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. Arts. 611, 615, 618 not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" ++ (if use25 then "; CGI 612/613: 10 % of gross estate liquidity if greater than the ordinary duty" else "") } })
  | "4300 Droits de mutation entre vifs (donations)" => .replace ((GaGlobal.model.families.filter (·.name == "4300 Droits de mutation entre vifs (donations)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. Arts. 605, 615 not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "5200 Taxe sur les véhicules de luxe (passenger cars above 10 CV: 20 000 or 30 000 FCFA per CV above 10, by age)" => .replace ((GaGlobal.model.families.filter (·.name == "5200 Taxe sur les véhicules de luxe (passenger cars above 10 CV: 20 000 or 30 000 FCFA per CV above 10, by age)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNAMGS employer contribution (private sector)", "Contribution foncière unique, other built property (15 % of rental value less 5 %)", "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. Taxe sur les vehicules de luxe (taxes diverses 3.1) not amended. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" } })
  | "2200 CNAMGS employer contribution (private sector)" =>
    .same "Caveat: the same PwC table shows CNSS 16 % while R8 read CNSS decree 0487 (employer 18 % in 2026), so the PwC table may lag for CNSS; no CNAMGS text of 2025-26 was found by R8 either. (Reviewer R13; builder B13, B)"
  | "4400 Droit de timbre (reviewer Z1)" => .same "reviewer RS 2026-11-23: Reviewer RS: Gabon CGI (Loi 027/2008) copy annotated to LF 2025 (research src ga/rs/cgi2025.txt; not an official host). R8 read LF 2026, LFR 2026 and the JO index: no stamp article amended in 2026. Arts. 698-801 read. LF 2025 set the dimension stamp at 500 F per page (art. 722, tagged L.F.2025), abrogated arts. 726-727 and allowed electronic stamps (art. 699). The text has no stamp on receipts (art. 788: quittances et reçus de toute nature are exempt), none on cheques and transfer orders (art. 757), and no proportional stamp on bills. Signatories of bilateral acts, and lenders and borrowers, are jointly liable (art. 700); the State's acts are borne by the other party (art. 701). Grade B because the source is an unofficial copy of the consolidated code. (reviewer Z1)"
  | "4100 Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)" => .replace ((GaGlobal.model.families.filter (·.name == "4100 Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)")).map fun f =>
      { f with run := fun a g p => if g.entity == .household then [] else (f.run a (y26StaticInput g) p).map fun ch => -- LF 2026 art. 4 (CGI 294 ter-294 quinquies): natural persons assessed by value and zone; zone not an input, so no 2025 rental-value amount
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | "4100 Contribution foncière unique, other built property (15 % of rental value less 5 %)" => .replace ((GaGlobal.model.families.filter (·.name == "4100 Contribution foncière unique, other built property (15 % of rental value less 5 %)")).map fun f =>
      { f with run := fun a g p => if g.entity == .household then [] else (f.run a (y26StaticInput g) p).map fun ch => -- LF 2026 art. 4 (CGI 294 ter-294 quinquies): natural persons assessed by value and zone; zone not an input, so no 2025 rental-value amount
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (GaGlobal.Y2026.Pit.k26.computeWith args c).toJson) "Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. IRPP scale, frais 20 % (art. 94), TCS and RCM 20 % not amended. Decree 0487 (18.12.2025) sets the employee CNSS pension contribution at 5 % up to 1 500 000 F a month (the 2025 model takes it as an optional input; CLEISS 2023 had 2,5 %); CNAMGS 2 % not changed by any text found. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Reviewer R8: LF 2026 (Loi 041/2025 of 30.12.2025, art. 4: the CGI articles it rewrites), LFR 2026 (Loi 002/2026 of 17.7.2026) and decree 0487/PR/MASI of 18.12.2025 read on journal-officiel.ga; the JO text index for ids 21750-22760 (March 2025-November 2026) was screened for tax laws, ordinances and decrees. No net wealth tax created. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Gabon) (reviewer R8; builder B9, A)" }],
    notes := ["GA 2026: kernel 2.10.0 dated model; family statuses in GaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => GaGlobal.Z1Records10.notes26 g ++ GaGlobal.Y2026.consumptionNotes26 g ++ GaGlobal.corporateNotes g ++ GaGlobal.capitalNotes g ++ GaGlobal.propertyNotes g ++ (let ev := TaxKernel.K.«eventDate».str g.raw; let death := TaxKernel.K.«deathDate».str g.raw; let r := (g.raw.setObjVal! TaxKernel.K.«eventDate».name (Lean.toJson "2025")).setObjVal! TaxKernel.K.«deathDate».name (Lean.toJson "2025"); let g25 : CanonGlobal := { g with year := 2025, raw := r }; if g.year == 2026 && ev.startsWith "2026" && death.startsWith "2026" && GaGlobal.completeCashMinimumEstate25 g25 then GaGlobal.transfersNotes g25 else GaGlobal.transfersNotes g) ++ GaGlobal.otherNotes g ++ GaGlobal.Y2026.otherNotes26 g ++ droppedNotes args g }

def model : GlobalModel := GaGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GaGlobal.Y2026

namespace GaGlobal
open TaxKernel TaxKernel.Global

/-- GA with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GaGlobal
