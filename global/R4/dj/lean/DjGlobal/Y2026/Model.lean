import DjGlobal.Model
import TaxKernel.Global2

/-!
# DJ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/dj.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/dj_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la valeur ajoutée | carried (unread): current general CGI187 unresolved. (Reviewer R8; builder B9, B) |
| 1200 Impôt sur les bénéfices professionnels (sociétés) | same (B): profit and withholding figures carried; 2026 amendment chain not fully consolidated; (Reviewer R8; builder B9, B) |
| 4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %) | same (B): Contribution fonciere (CGI arts. 137-144) not amended. (Reviewer R8; builder B9, B) |
| 4400 Droit d’enregistrement on sales of immovables (3 %) | same (B): CGI art. 499 as amended by Loi 2018-005/AN/18 art. 3: 3 %; art. 500 repealed by art. 4; LF2026 read, no new ordinary rate; (Reviewer R8; builder B9, B) |
-/

namespace DjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DjGlobal.model.families.filter fun f => ["5111 Taxe sur la valeur ajoutée", "1200 Impôt sur les bénéfices professionnels (sociétés)", "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)", "4400 Droit d’enregistrement on sales of immovables (3 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée" => .replace ((DjGlobal.model.families.filter (·.name == "5111 Taxe sur la valeur ajoutée")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: general rate carried; current CGI187 unresolved. (Reviewer R8; builder B9, B)" } })
  | "1200 Impôt sur les bénéfices professionnels (sociétés)" => .replace ((DjGlobal.model.families.filter (·.name == "1200 Impôt sur les bénéfices professionnels (sociétés)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: profit and withholding figures carried; 2026 amendment chain not fully consolidated; (Reviewer R8; builder B9, B)" } })
  | "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4100 Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Contribution fonciere (CGI arts. 137-144) not amended. (Reviewer R8; builder B9, B)" } })
  | "4400 Droit d’enregistrement on sales of immovables (3 %)" => .replace ((DjGlobal.model.families.filter (·.name == "4400 Droit d’enregistrement on sales of immovables (3 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CGI art. 499 as amended by Loi 2018-005/AN/18 art. 3: 3 %; art. 500 repealed by art. 4; LF2026 read, no new ordinary rate; (Reviewer R8; builder B9, B)" } })
  | "2200 CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)" => .same "same: Arrêté n° 2015-605/PR/MTRA art. 1 (400.000 FDJ/mois cap on non-pension branches; pension uncapped) and Décret n° 2020-208/PR/MTRA art. 4 (employer 4 % retraite + 11,7 % capped branches); LFR 2025 (Loi 189/AN/25) and LF 2026 (Loi 203/AN/25, JO 31/12/2025) read, unchanged"
  | "1100 Impôt sur les bénéfices professionnels (personnes physiques)" => .same "same: CGI art. 18, 19, 56 (25 % of the net taxable profit); LF 2026 (Loi 203/AN/25) and LFR 2025 (Loi 189/AN/25), read in full for this plan, do not amend them"
  | "4100 Contribution foncière sur les propriétés bâties (rents stated as rentalIncome)" => .same "same: CGI arts. 137-144 not amended (as for the asset family)"
  | "1100 Impôt sur les revenus des valeurs mobilières (dividends received)" => .same "2026 rule itself: CGI art. 90F-90L, art. 90G as restored by Loi 189/AN/25 art. 7 and kept by Loi 203/AN/25 Title II"
  | "1100 Impôt sur les plus-values (titres sociaux)" => .same "same: CGI arts. 63-68 with LF 2016 arts. 10-11 and LF 2022 art. 16 (10 %); kept by Loi 203/AN/25 Title II"
  | "4300 Droits d'enregistrement on gifts inter vivos and transfers on death (2 %)" => .same "same: CGI art. 491 (2 %); LF 2026 (Loi 203/AN/25) and LFR 2025 (Loi 189/AN/25) do not amend it"
  | _ => .unknown

/-- CNSS Prestations Familiales — Allocation Familiale (Régime Général), tax year 2026.
    Official primary statutes (Journal officiel de la République de Djibouti, journalofficiel.dj; CNSS cnss.dj):
    * Loi n° 73/AN/89/2ème L du 19 juin 1989 (JO n° 12 du 29/06/1989):
      - Art. 1er: "Bénéficient du régime des prestations familiales organisé par la présente loi, les travailleurs visés
        à l’article 1er de la loi instituant un Code du Travail." (salaried workers; wages > 0)
      - Art. 3: child and spouse residency in the Republic of Djibouti (not modelled; assumed met).
      - Art. 4 al. 2: minimum 120 hours or 18 days worked per month (not modelled; assumed met for positive wages).
      - Art. 6: "perçoivent des allocations familiales versées mensuellement pour chacun de leurs six premiers enfants
        à charge, depuis le premier jour de la naissance jusqu’à l’âge de quinze ans révolus."
        Extended limits (age < 18 apprentice earning <= 50 % SMIG; age < 21 student or incurable illness/infirmity)
        require child activity/disability status not present in `TaxKernel.Child` and are not modelled.
      - Art. 9: "Les Allocations Familiales sont versées à la personne qui assume la charge effective et permanente de
        l’enfant." (single payment per eligible child at household level, not doubled for two-earner households).
    * Arrêté n° 83-0207/PR/CPS du 22/01/1983 (JO n° 1 du 28/02/1983) art. 2: "mille quatre cent francs Djibouti
      (1.400 FD) par enfant et par mois" (16,800 FDJ/year per eligible child; max 100,800 FDJ/year for 6 children).
    * Loi n° 154/AN/02/4ème L du 31 janvier 2002 art. 103: "Les prestations familiales (allocations familiales et
      allocations de mariage) attribuées aux pensionnés sont supprimées." (pensioners without wages excluded).
    * Loi n° 168/AN/17/7ème L du 9 février 2017 (JO n° 3 du 15/02/2017) arts. 1–2: repeals art. 102 of Loi 154/AN/02
      and restores the 6-child cap under art. 6 of Loi 73/AN/89.
    * CNSS Djibouti (`https://cnss.dj/prestations-familiales/`, fetched 2026-12-04): confirms 1,400 FDJ/month per child
      up to 6 children in force; LF 2026 (Loi 203/AN/25) and LFR 2025 (Loi 189/AN/25) do not amend it.
    * CGI 2008 (Loi n° 42/AN/08/6ème L) art. 5(1) exempts family allowances from ITS; art. 12 grants no ITS child relief. -/
def cnssAllocFamMonth : Int := 1400
def cnssAllocFamYear : Int := 12 * cnssAllocFamMonth
def cnssAllocFamMaxChildren : Nat := 6

def cnssAllocFam2026 (c : Canon) : Int :=
  if !(c.adults.any fun a => a.wages > 0) then 0
  else
    let eligible := (c.children.filter fun ch => ch.age < 15).length
    Int.ofNat (min eligible cnssAllocFamMaxChildren) * cnssAllocFamYear

def out2026 (c : Canon) : Out :=
  let o := DjTax.out c
  let af := cnssAllocFam2026 c
  if af == 0 then o
  else
    { o with
      benefits := o.benefits + af,
      detail := o.detail ++ [Out.d "cnssAllocationsFamiliales" af] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cnssAllocFam2026 { id := "t0", adults := [{ wages := 2400000 }], children := [] } == 0
#guard cnssAllocFam2026 { id := "t1", adults := [{ wages := 2400000 }], children := [{ age := 5 }] } == 16800
#guard cnssAllocFam2026 { id := "t3", adults := [{ wages := 2400000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] } == 50400
#guard cnssAllocFam2026 { id := "t6", adults := [{ wages := 2400000 }], children := [{ age := 1 }, { age := 3 }, { age := 5 }, { age := 7 }, { age := 9 }, { age := 11 }] } == 100800
#guard cnssAllocFam2026 { id := "t7", adults := [{ wages := 2400000 }], children := [{ age := 1 }, { age := 2 }, { age := 3 }, { age := 4 }, { age := 5 }, { age := 6 }, { age := 7 }] } == 100800
#guard cnssAllocFam2026 { id := "t14", adults := [{ wages := 2400000 }], children := [{ age := 14 }, { age := 15 }] } == 16800
#guard cnssAllocFam2026 { id := "t2earner", adults := [{ wages := 1200000 }, { wages := 1200000 }], married := true, children := [{ age := 4 }, { age := 9 }] } == 33600
#guard cnssAllocFam2026 { id := "tse", adults := [{ selfEmployment := 2400000 }], children := [{ age := 5 }, { age := 8 }] } == 0
#guard cnssAllocFam2026 { id := "tpen", adults := [{ pension := 2400000 }], children := [{ age := 5 }, { age := 8 }] } == 0

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (out2026 c).toJson) "Reviewer R8: LF 2026 (Loi 203/AN/25/9eme L, 31.12.2025) read in full: ITS and employee CNSS not amended for 2026; adds CNSS Allocations Familiales cash benefit (Loi 73/AN/89 arts. 1, 6, 9; Arrêté 83-0207/PR/CPS art. 2; Loi 154/AN/02 art. 103; Loi 168/AN/17 art. 2; CGI art. 5(1), 12)",
    families := familyYear,
    absent := [],
    notes := ["DJ 2026: kernel 2.10.0 dated model; family statuses in DjGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => DjGlobal.consumptionNotes g ++ DjGlobal.corporateNotes g ++ DjGlobal.propertyNotes g ++ droppedNotes args g }

def model : GlobalModel := DjGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end DjGlobal.Y2026

namespace DjGlobal
open TaxKernel TaxKernel.Global

/-- DJ with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end DjGlobal
