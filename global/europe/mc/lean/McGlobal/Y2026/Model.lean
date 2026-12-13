import McGlobal.Model
import McGlobal.Y2026.PitLine
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# MC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/mc.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mc_cfg.json`.

| 2025 family | 2026 |
|---|---|
| TVA | unchanged (B, alignment with France) | same |
| ISB, others | unknown | |
-/

namespace McGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée (Monaco) (pass 13)" =>
    .same "TVA 20 % / 10 % / 5,5 % / 2,1 % unchanged for 2026 by alignment with France (1963 Franco-Monegasque convention; research mc.json, B); French item-level changes (waste collection 10 -> 5,5 % from 1.3.2026) are not items of this family Code des taxes sur le chiffre d’affaires, art. 87 I, III, 88–91 : mêmes plafonds ordinaires pour les activités continues ; OS 12.056 arts. 5 et 6 : démarrage en cours d’année non liquidé. Énergie : Code des taxes sur le chiffre d’affaires, arts. 51 et 52-0 B ; OS 11.430 du 8 août 2025, art. 2 II, « périodes débutant à compter du 1er août 2025 ». Avant cette date, 5,5 % pour les abonnements de gaz naturel combustible en réseau et d’électricité en réseau à 36 kVA au plus par abonné et site ; 20 % sur la consommation et sur les abonnements ordinaires postérieurs. Même critère de période en 2026. Code des taxes sur le chiffre d’affaires, art. 59 : « soit remboursables aux assurés sociaux soit agréés à l'usage des établissements de soins » et « médicaments soumis à l'autorisation temporaire d'utilisation », 2,10 % ; art. 53 : « destinés à l'usage de la médecine humaine et faisant l'objet d'une autorisation de mise sur le marché […] qui ne sont pas visés par l'article 59 », 10 %. Spécialités ordinaires pour les années 2025 et 2026."
  | "1200 Impôt sur les bénéfices (pass 9)" =>
    .same "LegiMonaco consolidated ISB ordinance as captured on 8.5.2026: art. 21 (replaced by Ord. 7.174 of 24.10.2018) \"À compter du 1er janvier 2022, le taux normal est fixé à 25 %\"; no modifying ordonnance dated 2023-2026 in the text notes. (Reviewer R19; builder B15, A)"
  | "4400 Droits d'enregistrement (mutations immobilières) (reviewer F2)" => .same "Loi 580, arts. 2, 12(1), 13 bis(1); lois 1.381 art. 17 et 1.548 arts. 1, 9, 18 et 30: valeur vénale, 4,75 %, minimum 50 euros; loi 1.211 art. 4. Même régime en 2025 et 2026."
  | "4300 Inheritance and gift tax (reviewer F2)" => .same "NEEDS25 (reviewer R22): Inheritance and gift duties on property situated in Monaco, whatever the domicile of the deceased or donor (Government of Monaco Mon Service Public inheritance page captured 15.10.2025, last updated 07/03/2023, and as served 23.11.2026, last updated 30/07/2026; same table): rate by the heir's relationship, on the share received, no allowance stated: 0 % direct line and spouses, 8 % brothers and sisters, 10 % uncles, aunts, nephews and nieces, 13 % other relatives, 16 % unrelated persons. Gifts follow the same tariff (Tax in Monaco page: tax on inheritance and gifts). (reviewer F2) Loi 276 art. 1 (loi 1.481 art. 56), loi 580 art. 16; France–Monaco succession convention arts. 1–2. Classes domestiques ordinaires, précisions communes aux deux années."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [] ++ [{ oecd := .pit, why := "1100: not levied in 2025 and 2026: Monaco levies no personal income tax, so neither gains nor other income of individuals bear an 1100 tax (the 1.x model books income tax 0): NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording: residents other than French nationals (taxed by France under the 1963 convention) pay no income tax, and the only direct tax is the business profit tax, so gains of individuals are not taxed in Monaco. (reviewer F2)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording. (reviewer F2)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording. (reviewer F2)" }],
    notes := ["MC 2026: kernel 2.10.0 dated model; family statuses in McGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => McGlobal.F2Gifts10.notes26 g ++ McGlobal.Consumption.franchiseNotes g ++ McGlobal.F2Property7.notes26 g ++ McGlobal.Corporate.mcIsbNotes g ++ McGlobal.Consumption.alcoholExciseNotes g ++ McGlobal.Other.registrationNotes g ++ McGlobal.Consumption.classifiedBasketNotes g ++ McGlobal.Social.unsupported args g }

/- Contributions of a travailleur indépendant to the CAMTI and the CARTI (2 Dec 2026). Caisses Sociales de Monaco,
«Lettre d'information aux Travailleurs indépendants, CAMTI - CARTI, oct. 2026»: CAMTI «cotisation trimestrielle
... 1 128 €»; CARTI «montant de la cotisation trimestrielle» classe 1 564,84 €, classe 2 1 129,68 €, classe 3
1 694,52 €, classe 4 2 259,36 € (1 to 4 points a month); the class is chosen each 1 October; classe 1 is a «régime
dérogatoire» open at resources of a «moyenne mensuelle inférieure à 3 000 €» (Arrêté Ministériel 2026-366). Both are
fixed amounts, not a share of income. The year is taken as four quarters at the amounts called from October 2026
(the amounts of the exercice ending September 2026 are not held). Class: `adults[].mcCartiClass` (1-4); absent,
classe 1 when `selfEmployment` / 12 is under 3 000 €, otherwise classe 2 (the lowest class then open). -/
/-- The calendar year 2026 spans two social-fund years (each from 1 October): nine months at the rates of 2025-26 and
three at those of 2026-27 (3 Dec 2026, from the ministerial orders held with the model's sources). CAMTI: Arrêté
Ministériel n° 2025-580, «3,7449 % du plafond» (9 800 €: 367 € a month) and n° 2026-633, «3,76 % du plafond»
(10 000 €: 376 € a month). CARTI, lowest class: 12 % of the basic salary of the Arrêtés Ministériels n° 2025-584
(1 528 €: 183,36 € a month) and n° 2026-638 (1 569 €: 188,28 € a month); Loi n° 644 art. 10. -/
def camtiYear : Int := 9 * 367 + 3 * 376
def cartiClass (annual selected : Int) : Int :=
  if selected ≥ 1 && selected ≤ 4 then selected else if pos annual < 12 * 3000 then 1 else 2
def cartiYear (cls : Int) : Int := divR .halfUp ((3 * 55008 + 56484) * cls) 100

-- provenance: statute (A.M. 2025-580 «3,7449 % du plafond» 367 €/month x 9 + A.M. 2026-633 «3,76 % du plafond» 376 €/month x 3 = 3303 + 1128 = 4431; CARTI Loi 644 art. 10, A.M. 2025-584/2026-638: 550,08 € x 3 + 564,84 € = 2215,08 € per class point; class 3 = 6645,24 -> 6645 €, class 2 = 4430,16 -> 4430 €)
#guard camtiYear == 4431 && cartiYear 3 == 6645 && cartiYear 2 == 4430
-- provenance: statute (Loi 644 art. 10 / A.M. 2026-366: classe 1 below a monthly average of 3 000 €; 35 999 € / 12 < 3 000 -> 1, 36 000 € / 12 = 3 000 -> 2; an elected class 4 is kept)
#guard cartiClass 35999 0 == 1 && cartiClass 36000 0 == 2 && cartiClass 36000 4 == 4
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard camtiYear == 4431 ∧ cartiYear 1 == 2215 ∧ cartiYear 2 == 4430 ∧ cartiYear 4 == 8860 ∧ cartiClass 100000 0 == 2 ∧ cartiClass 20000 0 == 1 ∧ cartiClass 20000 3 == 3

def selfEmployedFamily26 : Family :=
  { name := "2300 CAMTI and CARTI contributions (travailleur indépendant)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let records := ((g.household.raw.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
      (g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        let sel := ((records[i]?.getD Lean.Json.null).getObjValAs? Int "mcCartiClass").toOption.getD 0
        some [charge .sscSelf "CAMTI (assurance maladie, accident et maternité des travailleurs indépendants)" a.selfEmployment pos (fun _ => camtiYear)
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "CAMTI: 3,7449 % of the 9 800 € ceiling to September 2026 (A.M. 2025-580), 3,76 % of 10 000 € from October (A.M. 2026-633): 9 x 367 € + 3 x 376 €"),
          charge .sscSelf "CARTI (retraite des travailleurs indépendants)" a.selfEmployment pos (fun x => cartiYear (cartiClass x sel))
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "CARTI: 12 % of the basic salary per class point (Loi 644 art. 10): 550,08 € a quarter to September 2026 (A.M. 2025-584), 564,84 € from October (A.M. 2026-638); classe 1 at resources under 3 000 € a month (A.M. 2026-366)")]).flatten }

/-!
Employer social contributions for tax year 2026 (2200, private-sector commercial employer).
Calendar year 2026 spans two social-fund exercises (from 1 October): 9 months (`McTax26.p1`, Jan–Sep 2026,
exercice 2025–2026) and 3 months (`McTax26.p2`, Oct–Dec 2026, exercice 2026–2027); unemployment ceiling
applies from 1 January 2026 across all 12 months. Wages spread evenly over 12 months, rounded half-up to the
nearest euro (`McTax26.toEuros`), matching the employee contribution rules in `McTax26`.

Official sources (held copies in `mc/law/`):
- CCSS + OMT + CGCS (employer only): Règlement intérieur de la CCSS (A.M. n° 91-688 du 20 déc. 1991, arts. 1–2,
  15–17, 21–23, 25; `payroll-csm-rules.pdf.gz`, SHA-256 `10074514293235eb307ed3701d497ec10a3db20c07887020d58428920428dadc`);
  CGCS Avenant n° 15 ter du 11 avril 2006 (Journal de Monaco n° 7756 du 19/05/2006); CSM Cotisations tables
  `csm_cotis_20251215024732.html` (SHA-256 `026c66dc7254a4de665b1041ec53e80b64897d16f31535d7de5e39c1000ba8a6`:
  « Employeur 01/10/2025 13,15 % 0,25 % 13,40 % 0,05 % 13,45 % », « C.C.S.S. 01/10/2025 9 800,00 € 117 600,00 € »)
  and `csm_cotisations_2026-11-20.html` (SHA-256 `f14a18c91c9704e514393ee79162b7f83dc6cfca2f9e7cd31ada1c09cad5e51d`:
  « Employeur 01/10/2026 13,15 % 0,25 % 13,40 % 0,05 % 13,45 % », « CCSS 01/10/2026 10 000,00 € 120 000,00 € »).
- CAR (employer share): Loi n° 455 du 27 juin 1947 arts. 8 ter, 9 (mod. Loi n° 1.392 art. 3: « taux de base fixe est
  établi pour l'employeur et le salarié à 6,15 % chacun »); A.M. n° 2025-586 & 2026-640 art. 1 (« fixé à 1,30 % pour
  l'employeur »); A.M. n° 2025-585 art. 1 (« 0,88 % pour l'exercice 2025-2026 » -> 8,33 % total); A.M. n° 2026-639
  art. 1 (« 0,94 % pour l'exercice 2026-2027 » -> 8,39 % total); ceilings = 4 × salaire mensuel de base: A.M. n° 2025-584
  art. 1 (« 1.528 € » -> 6 112 €) and A.M. n° 2026-638 art. 1 (« 1.569 € » -> 6 276 €).
- Assurance chômage (employer share): Avenant du 6 juin 2025 (extension territoriale à Monaco de la convention
  d'assurance chômage du 15 nov. 2024); CSM table `csm_cotisations_2026-11-20.html` (« Employeur 01/01/2026 4,00 % »,
  « Assurance chômage 01/01/2026 16 020,00 € 192 240,00 € »).
- CMRC (employer share, 60 %): Loi n° 1.544 du 20 avril 2023 (`journal-cmrc-1544.html.gz`, SHA-256
  `c8fb7cdbead5120be54920f0a11ac57cd0775066bd59569b68c58f8bc09db1ec`), art. 27 (« Les cotisations sont réparties à
  raison de 60 % à la charge de l'employeur et de 40 % à la charge du salarié »), art. 28 (TA 10,02 % = 7,87 % + 2,15 %
  -> employer 6,012 %; TB 24,29 % = 21,59 % + 2,70 % between TA and 8 × TA -> employer 14,574 %); ceilings A.M. n°
  2025-589 art. 1 (« 3.971 euros ») and A.M. n° 2026-643 art. 1 (« 4.067 € »).

Conditions:
- Modelled: private-sector commercial employer (`g.entity != .company`, `a.wages > 0`), CGCS-subject (13,45 %),
  annual wage spread evenly over 12 months.
- Not modelled: non-CGCS domestic employers (13,40 %), risk-rated private workplace-accident insurance (Loi n° 636)
  and its 3 % levy (A.M. 2025-694), construction CCPB (0,50 %), and aggregate `company.payroll` (no per-employee
  wage split to apply monthly ceilings and TA/TB bands).
-/
def ccssEmp26 (w : Int) : Int :=
  McTax26.toEuros (McTax26.p1.months * 134500 * McTax26.capA 9800 w
    + McTax26.p2.months * 134500 * McTax26.capA 10000 w)

def carEmp26 (w : Int) : Int :=
  McTax26.toEuros (McTax26.p1.months * 83300 * McTax26.capA McTax26.p1.car w
    + McTax26.p2.months * 83900 * McTax26.capA McTax26.p2.car w)

def unempEmp26 (w : Int) : Int :=
  McTax26.toEuros (McTax26.p1.months * 40000 * McTax26.capA McTax26.p1.unemp w
    + McTax26.p2.months * 40000 * McTax26.capA McTax26.p2.unemp w)

def cmrcEmp26 (w : Int) : Int :=
  McTax26.toEuros (sumInts (McTax26.periods.map fun p =>
    p.months * (60120 * McTax26.capA p.ta w
      + 145740 * (McTax26.capA (8 * p.ta) w - McTax26.capA p.ta w))))

-- provenance: independent (hand arithmetic at a wage of 512 345 €, all ceilings binding, rates and ceilings as quoted in the docstring above:
--   CCSS 13,45 %: 9/12 x 0,1345 x 117 600 + 3/12 x 0,1345 x 120 000 = 11 863,8 + 4 035 = 15 897,9 -> 15 898;
--   CAR 8,33 % / 8,39 %: 9/12 x 0,0833 x 73 344 + 3/12 x 0,0839 x 75 312 = 4 582,1664 + 1 579,6692 = 6 161,8356 -> 6 162;
--   chômage 4,00 % x 12 x 16 020 = 7 689,6 -> 7 690;
--   CMRC 60 %: 9/12 x (0,06012 x 47 652 + 0,14574 x 333 564) + 3/12 x (0,06012 x 48 804 + 0,14574 x 341 628) = 51 789,582 -> 51 790)
#guard ccssEmp26 512345 == 15898 && carEmp26 512345 == 6162 && unempEmp26 512345 == 7690 && cmrcEmp26 512345 == 51790
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ccssEmp26 36168 == 4865 && carEmp26 36168 == 3018 && unempEmp26 36168 == 1447 && cmrcEmp26 36168 == 2174
#guard ccssEmp26 180840 == 15898 && carEmp26 180840 == 6162 && unempEmp26 180840 == 7234 && cmrcEmp26 180840 == 22251

def employerSocialFamily26 : Family :=
  { name := "2200 Employer social contributions (CCSS, CAR, Assurance chômage, CMRC)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.wages ≤ 0 then none else
        some [charge .sscEmployer "CCSS, OMT et CGCS (part employeur)" a.wages pos ccssEmp26
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "CCSS 13,15 % + OMT 0,25 % + CGCS 0,05 % = 13,45 % (A.M. 91-688; Avenant 15 ter; CSM 2025-26/2026-27): plafond mensuel 9 800 € jan-sep, 10 000 € oct-déc 2026"),
          charge .sscEmployer "CAR (Caisse Autonome des Retraites, part employeur)" a.wages pos carEmp26
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "Loi 455 arts. 8 ter, 9; A.M. 2025-584/585/586 (8,33 % sur plafond 6 112 € jan-sep) et A.M. 2026-638/639/640 (8,39 % sur plafond 6 276 € oct-déc 2026)"),
          charge .sscEmployer "Assurance chômage (UNEDIC, part employeur)" a.wages pos unempEmp26
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "Avenant du 6 juin 2025 (extension Monaco); CSM 01/01/2026: 4,00 % sur plafond mensuel 16 020 €"),
          charge .sscEmployer "CMRC (retraite complémentaire, part employeur 60 %)" a.wages pos cmrcEmp26
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "Loi 1.544 arts. 27–28 (60 % employeur: 6,012 % TA, 14,574 % TB jusqu'à 8 TA); plafonds TA 3 971 € jan-sep (A.M. 2025-589), 4 067 € oct-déc 2026 (A.M. 2026-643)")]).flatten }

def model : GlobalModel :=
  { McGlobal.model.forYear plan with
    families := (McGlobal.model.forYear plan).families ++ [selfEmployedFamily26, employerSocialFamily26],
    unsupported := fun args g =>
      ((McGlobal.model.forYear plan).unsupported args g).filter (fun s =>
        !s.startsWith "2300 Independent-worker contributions not computed"
        && (g.entity == .company && g.company.payroll > 0 || !s.startsWith "2200 Employer social contributions")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (McGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end McGlobal.Y2026

namespace McGlobal
open TaxKernel TaxKernel.Global

/-- MC with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end McGlobal
