import CgGlobal.Model
import CgGlobal.Y2026.PitLine
import CgGlobal.Y2026.Corporate
import CgGlobal.Y2026.Consumption

/-!
# CG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5121 Droits d'accises | changed: sugary drinks 10 % (LF 2026 item 21) |
| 1200 Impôt sur les sociétés | changed: IS 28 %, minimum de perception 1 %, IRCM 15 % on dividends and loan interest to non-residents (CGI tome 1 arts. 86 A-D, 110 A) |
| 5111 Taxe sur la valeur ajoutée (with centimes additionnels) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 5200 Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 2200 CNSS pensions, employer share (8 %, up to 1 200 000 F a month) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
| 3000 Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month) | same: LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI c |
-/

namespace CgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée (with centimes additionnels)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). VAT 18 % + centimes additionnels unchanged (VAT law arts. 22, 38 A not amended). LF 2026 item 20 replaces annex 3 (essential goods exempt: meat and poultry, sea fish, salted fish, wheat, maize, vegetable oil, baby food, salt, pharmaceuticals, fertiliser, school books...) and annex 5 (reduced rate: milk, tomato, rice, wheat flour, sugar, bakery products, salt), and caps cash expenses deductible at 200 000 F (art. 24). NOT BUILDABLE as rate changes: the model has no reduced rate and its food lines are not mapped to these tariff lists. | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "5200 Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). Item 2: \"Section 6 : Taxe sur les vehicules de tourisme des societes : Sans changement\". The taxe de roulage (arts. 356-359, all vehicles, 7 000-90 000 F + parking 5 000-10 000 F) has new rates from 2026 (not modelled). | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "2200 CNSS family benefits 10,03 % and work accidents 2,25 % (employer, up to 600 000 F a month)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). LF 2026 art. 5: \"Les taux de cotisations ... de securite sociale et d assurance maladie universelle demeurent ceux fixes par les textes en vigueur\" (rates of LF 2025 art. 9 as modelled; ceilings as in the 2025 model, from CLEISS 2023). For 2026 the State pays half the employer contributions of the first 25 000 new declarants (not modelled). | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "2200 CAMU (universal health insurance) employer contribution (4,55 %, up to 600 000 F a month)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). CAMU rate kept by LF 2026 art. 5 (see entry 6). | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "2200 CNSS pensions, employer share (8 %, up to 1 200 000 F a month)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). CNSS pension rate kept by LF 2026 art. 5 (see entry 6). | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "3000 Fonds national de construction 2 % and ACPE/FONEA 0,5 % (employer, up to 1 200 000 F a month)" =>
    .same "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). LF 2026 item 23 changes only the split of the taxe unique sur les salaires (Etat 27 %, FIGA 10 %, FONEA 23 %, ACPE 10 %, FNH 5 %, ADPME 5 %, ACPCE 5 %, Universite 5 %, ANIRSJ 10 %), not its rate. Errata: the 2025 model charges FNC 2 % + ACPE/FONEA 0,5 % from CLEISS 2023; the TUS of LF 2025 point 26 may have replaced them (rate not read). | earlier: not read. Unlock: Loi de finances 2026 (Congo)"
  | "5121 Droits d'accises" => .replace [CgGlobal.Y2026.excise26]
  | "1200 Impôt sur les sociétés" => .replace [CgGlobal.Y2026.corporate26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (CgGlobal.Y2026.Pit.k26.computeWith args c).toJson) "LF 2026 (Loi n 42-2025 of 31.12.2025, JO special 3-2026) read: art. 47 paragraph 1 lists every CGI change (1. transposition of CEMAC Directive 0119/25 rewriting IS, ITS and IRCM; 2. transfers and abolitions; 3-19 other articles), paragraph 2 the non-codified texts (20 VAT law, 21 excise, 22 pylons, 23 TUS). IRPP on salaries replaced by the impot sur les traitements et salaires (CGI tome 1 arts. 114-116 I, CEMAC transposition), applying from 2026 (art. 116 I 2). Base: gross pay and benefits; 20 % deduction on the amount net of employee pension contributions (art. 116); net rounded down to 1 000 F and divided by parts (art. 116 B: 1 single, 2 married, +0,5 per child, max 6,5; art. 116 C 1,5 cases); per-part scale (art. 116 G): 1 200 F flat on 0-615 000, 10 % to 1 500 000, 15 % to 3 500 000, 20 % to 5 000 000, 30 % above; minimum 1 200 F where pay is below the SMIG; monthly withholding. The 2025 IRPP floor of 265 000 F and the 1/15/30/45/50 % scale no longer apply to salaries. employee CNSS and CAMU rates unchanged (art. 5). Full chapter text: research/src/cg/r8/cg_its_2026_lf2026.txt. | earlier: not read. Unlock: Loi de finances 2026 (Congo)",
    families := familyYear,
    absent := [],
    notes := ["CG 2026: kernel 2.10.0 dated model; family statuses in CgGlobal/Y2026/Model.lean"],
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
def cgAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (arrField g.raw "assets").toList.getD i Lean.Json.null

def cgZoneAmount (z : Int) : Int :=
  if z == 1 then 10000 else if z == 2 then 5000 else if z == 4 then 2500 else if z == 5 then 1500
  else if z == 6 then 750 else if z == 7 then 500 else if z == 8 then 100 else 5000

def impotFoncier26 : Family :=
  { name := "4100 Impôt foncier annuel (parcelle bâtie ou non bâtie)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        some (flatCharge .propertyRecurrent "Impôt foncier annuel (tarif par zone)" (cgZoneAmount (intField (cgAssetJson g i) "cgFoncierZone"))
          (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Loi n° 42-2025 (loi de finances 2026) point 26, droits fonciers exceptionnels art. 3 A 1: 10 000 / 5 000 / 5 000 / 2 500 / 1 500 / 750 / 500 / 100 F CFA by zone; Zone 3 where cgFoncierZone is not given")) }

#guard ((impotFoncier26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 30000000 }] } []).map (·.due)) == [5000]

def model : GlobalModel :=
  { CgGlobal.model.forYear plan with
    families := (CgGlobal.model.forYear plan).families ++ [impotFoncier26] }

#guard (CgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CgGlobal.Y2026

namespace CgGlobal
open TaxKernel TaxKernel.Global

/-- CG with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CgGlobal
