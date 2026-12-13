import CgGlobal.Model
import CgGlobal.Y2026.PitLine
import CgGlobal.Y2026.Corporate
import CgGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cg.json` (reviewer R8 rows cg pit, 0-3, 6-10: LF 2026 Loi 42-2025, CEMAC Directive 0119/25 transposed) by builder B9. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5121 Droits d'accises | changed (A): sugary drinks 10 % (LF 2026 item 21) |
| 1200 Impôt sur les sociétés | changed (A): IS 28 %, minimum de perception 1 %, IRCM 15 % on dividends and loan interest to non-residents (CGI tome 1 arts. 86 A-D, 110 A) |
| 5111 Taxe sur la valeur ajoutée (with centimes additionnels) | same (A): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 5200 Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above) | same (B): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month) | same (A): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month) | same (A): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CNSS pensions, employer share (8 %, up to 1 200 000 F a month) | same (A): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 3000 Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month) | same (B): Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
-/

namespace CgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée (with centimes additionnels)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). VAT 18 % + centimes additionnels unchanged (VAT law arts. 22, 38 A not amended). LF 2026 item 20 replaces annex 3 (essential goods exempt: meat and poultry, sea fish, salted fish, wheat, maize, vegetable oil, baby food, salt, pharmaceuticals, fertiliser, school books...) and annex 5 (reduced rate: milk, tomato, rice, wheat flour, sugar, bakery products, salt), and caps cash expenses deductible at 200 000 F (art. 24). NOT BUILDABLE as rate changes: the model has no reduced rate and its food lines are not mapped to these tariff lists. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, A)"
  | "5200 Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). Item 2: \"Section 6 : Taxe sur les vehicules de tourisme des societes : Sans changement\". The taxe de roulage (arts. 356-359, all vehicles, 7 000-90 000 F + parking 5 000-10 000 F) has new rates from 2026 (not modelled). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, B)"
  | "2200 CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). LF 2026 art. 5: \"Les taux de cotisations ... de securite sociale et d assurance maladie universelle demeurent ceux fixes par les textes en vigueur\" (rates of LF 2025 art. 9 as modelled; ceilings as in the 2025 model, from CLEISS 2023). For 2026 the State pays half the employer contributions of the first 25 000 new declarants (not modelled). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, A)"
  | "2200 CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). CAMU rate kept by LF 2026 art. 5 (see entry 6). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, A)"
  | "2200 CNSS pensions, employer share (8 %, up to 1 200 000 F a month)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). CNSS pension rate kept by LF 2026 art. 5 (see entry 6). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, A)"
  | "3000 Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month)" =>
    .same "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). LF 2026 item 23 changes only the split of the taxe unique sur les salaires (Etat 27 %, FIGA 10 %, FONEA 23 %, ACPE 10 %, FNH 5 %, ADPME 5 %, ACPCE 5 %, Universite 5 %, ANIRSJ 10 %), not its rate. Errata: the 2025 model charges FNC 2 % + ACPE/FONEA 0,5 % from CLEISS 2023; the TUS of LF 2025 point 26 may have replaced them (rate not read). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, B)"
  | "5121 Droits d'accises" => .replace [CgGlobal.Y2026.excise26]
  | "1200 Impôt sur les sociétés" => .replace [CgGlobal.Y2026.corporate26]
  | "4300 Droits de mutation à titre gratuit (CGI tome 2 arts. 238-243)" =>
    .same "LF 2026 (Loi 42-2025) amends tome 2 arts. 8 bis, 8 ter, 226, 259, 263, not arts. 238-243 (read 3 Dec 2026); CGI tome 2 finances.gouv.cg edition (B: edition date not established)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (CgGlobal.Y2026.Pit.k26.computeWith args c).toJson) "Reviewer R8: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). IRPP on salaries replaced by the impot sur les traitements et salaires (CGI tome 1 arts. 114-116 I, CEMAC transposition), applying from 2026 (art. 116 I 2). Base: gross pay and benefits; 20 % deduction on the amount net of employee pension contributions (art. 116); net rounded down to 1 000 F and divided by parts (art. 116 B: 1 single, 2 married, +0,5 per child, max 6,5; art. 116 C 1,5 cases); per-part scale (art. 116 G): 1 200 F flat on 0-615 000, 10 % to 1 500 000, 15 % to 3 500 000, 20 % to 5 000 000, 30 % above; minimum 1 200 F where pay is below the SMIG; monthly withholding. The 2025 IRPP floor of 265 000 F and the 1/15/30/45/50 % scale no longer apply to salaries. employee CNSS and CAMU rates unchanged (art. 5). Full chapter text: research/src/cg/r8/cg_its_2026_lf2026.txt. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Congo) (reviewer R8; builder B9, A)",
    families := familyYear,
    absent := [],
    notes := ["CG 2026: kernel 2.10.0 dated model; family statuses in CgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CgGlobal.Y2026.consumptionNotes26 g ++ CgGlobal.Y2026.corporateNotes26 g ++ CgGlobal.socialNotes g }

/-- Impôt foncier annuel on a parcel (2 Dec 2026). Loi n° 42-2025 du 31 décembre 2025 portant loi de finances pour
l'année 2026 (Journal officiel, édition spéciale n° 3-2026 du 5 janvier 2026, sgg.cg, read 2 Dec 2026), point 26,
droits fonciers exceptionnels (loi n° 17-2000 as amended), article 3, A, 1: «Impôt foncier annuel sur la détention
ou la propriété d'une parcelle de terrain bâtie ou non bâtie»: Zone 1, centres-villes de Brazzaville et de
Pointe-Noire, 10 000 F CFA; Zone 2, centres-villes des autres communes de plein exercice, 5 000; Zone 3,
arrondissements non périphériques de Brazzaville et de Pointe-Noire, 5 000; Zone 4, arrondissements non
périphériques des autres communes, 2 500; Zone 5, arrondissements périphériques de Brazzaville et de Pointe-Noire,
1 500; Zone 6, arrondissements périphériques des autres communes, 750; Zone 7, chefs-lieux des districts, 500;
Zone 8, villages, 100. One amount for each `home`, `realEstate` or `land` asset of a household, by the asset's
`cgFoncierZone` (1 to 8); where it is absent the parcel is taken in Zone 3 (a non-peripheral arrondissement of the
capital, 5 000). Not modelled: the contribution foncière des propriétés bâties of the Code général des impôts
(tome 1), not read; the flat tax on customary land by hectare. -/
def cgAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def cgZoneAmount (z : Int) : Int :=
  if z == 1 then 10000 else if z == 2 then 5000 else if z == 4 then 2500 else if z == 5 then 1500
  else if z == 6 then 750 else if z == 7 then 500 else if z == 8 then 100 else 5000

def impotFoncier26 : Family :=
  { name := "4100 Impôt foncier annuel (parcelle bâtie ou non bâtie)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        some (flatCharge .propertyRecurrent "Impôt foncier annuel (tarif par zone)" (cgZoneAmount (TaxKernel.K.«cgFoncierZone».int (cgAssetJson g i)))
          (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Loi n° 42-2025 (loi de finances 2026) point 26, droits fonciers exceptionnels art. 3 A 1: 10 000 / 5 000 / 5 000 / 2 500 / 1 500 / 750 / 500 / 100 F CFA by zone; Zone 3 where cgFoncierZone is not given")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((impotFoncier26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 30000000 }] } []).map (·.due)) == [5000]

/-- Droits d'enregistrement on a purchase of an immovable (3 Dec 2026). Code général des impôts, tome 2, livre 1
(finances.gouv.cg), art. 263 as rewritten by the loi n° 1-2018 du 29 janvier 2018 portant loi de finances (Journal
officiel, édition spéciale n° 2-2018, sgg.cg, read 3 Dec 2026): «Les adjudications, ventes, reventes, cessions,
rétrocessions ... et tous autres actes civils et judiciaires translatifs de propriété ou d'usufruit de biens
immeubles à titre onéreux, sont assujettis à un droit de 8%»; loi n° 42-2025 (loi de finances 2026): «Article 263,
Alinéa 1 : Sans changement». Art. 4: «Les droits sont assis sur les sommes et valeurs arrondies au millier de francs
inférieur»; art. 32: the base is the stated price with the charges in capital; art. 94 (livre 1): the duties are
borne by «les débiteurs et nouveaux possesseurs» unless the deed says otherwise: the purchaser. The finance laws of
2020 to 2022 are scanned images and were not read for a change of art. 263.
Taxes de publicité foncière (tome 2, titre V, loi n° 17-2000) arts. 93-95: «transcription : 5‰», «frais de
conservation : 2‰», each with «un minimum de perception de 20 000 francs», paid by the applicant: booked with the
purchase. Not booked: the fixed filing and publication fees (20 000 francs each) and the 1 % land-sale tax of the
loi de finances 2026 point 27, whose bearer is not named. -/
def cgEnregistrement (price : Int) : Int := divR .down (8 * (divR .down price 1000 * 1000)) 100

def cgPubliciteFonciere (price : Int) : Int :=
  if price ≤ 0 then 0 else max 20000 (divR .down (5 * price) 1000) + max 20000 (divR .down (2 * price) 1000)

def droitsEnregistrement26 : Family :=
  { name := "4400 Droits d'enregistrement et taxes de publicité foncière (vente d'immeuble)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && p.price > 0).flatMap fun (p, i) =>
        [flatCharge .transactions "Droits d'enregistrement, vente d'immeuble (8 %)" (cgEnregistrement p.price) (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "CGI tome 2 art. 263 (loi n° 1-2018; unchanged by loi n° 42-2025): 8 % of the price rounded down to the thousand; art. 94: borne by the new owner"),
         flatCharge .transactions "Taxes de publicité foncière (transcription 5 ‰, conservation 2 ‰)" (cgPubliciteFonciere p.price) (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "CGI tome 2 titre V arts. 93-95: transcription 5 ‰ and conservation 2 ‰, at least 20 000 francs each")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cgEnregistrement 30000500 == 2400000
#guard cgPubliciteFonciere 30000000 == 210000
#guard cgPubliciteFonciere 1000000 == 40000

def model : GlobalModel :=
  { CgGlobal.model.forYear plan with
    families := (CgGlobal.model.forYear plan).families ++ [impotFoncier26, droitsEnregistrement26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard CgGlobal.model.families.all fun f => (f.name == CgGlobal.corporate.name) == f.isFamily CgGlobal.corporate
#guard model.families.all fun f => (f.name == CgGlobal.corporate.name) == f.isFamily CgGlobal.corporate
#guard CgGlobal.model.families.all fun f => (f.name == CgGlobal.fncAcpe.name) == f.isFamily CgGlobal.fncAcpe
#guard model.families.all fun f => (f.name == CgGlobal.fncAcpe.name) == f.isFamily CgGlobal.fncAcpe
#guard CgGlobal.corporate.id.isSome
#guard CgGlobal.fncAcpe.id.isSome
end CgGlobal.Y2026

namespace CgGlobal
open TaxKernel TaxKernel.Global

/-- CG with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CgGlobal
