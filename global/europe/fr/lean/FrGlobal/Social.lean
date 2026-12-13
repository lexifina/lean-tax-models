import FrGlobal.Pit
import TaxKernel.Global2.Employer
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.FamilyIds

/-!
# FR 2025: employer social contributions (2200) and payroll taxes (3000)

Source: CLEISS (the French public liaison body for social security), its table of the social-security and unemployment contribution rates at 1 January 2025, cleiss.fr as captured by the Internet Archive on 2025-09-29 (`fr/law/cleiss_taux_wb20250929.html`); facts only, in our words. SMIC at 31.12.2023 from vie-publique.fr (Internet Archive 2024-02-06, `fr/law/vie_publique_smic_2024.html`; facts only).
* Maladie, maternité, invalidité, décès, employer share: 13 % of the whole pay; 7 % for an employee paid at most 2,25 times the SMIC (the table's note 1 takes the SMIC at 31.12.2023; for 2025, D. 241-1-2 takes the SMIC of 1.1.2025: see the FT review below)
* Allocations familiales, employer share: 5,25 % of the whole pay; 3,45 % when the employer is within the réduction générale and the year's pay is at most 3,3 times the SMIC (note 4, same SMIC date; D. 241-3-2 for 2025)
* CSA: 0,3 %. Capped old-age insurance: 8,55 % up to the monthly ceiling (3 925 €). Uncapped old-age insurance: 2,02 % of the whole pay
* Unemployment insurance: 4,05 %, lowered to 4 % from 1 May 2025 (note 6); AGS: 0,25 %; both up to four monthly ceilings (15 700 €)
* Agirc-Arrco, employer shares: tranche 1 (up to 3 925 €) 4,72 % plus CEG 1,29 %; tranche 2 (3 925 € to 31 400 €) 12,95 % plus CEG 1,62 %; CET 0,21 % for every employee, cadre or not, whose pay exceeds the ceiling
* vie-publique.fr (2024): the gross hourly SMIC became 11,65 € on 1.1.2024, 1 766,92 € a month, 19,72 € a month more than before: so 1 747,20 € a month at 31.12.2023

## FT review (2026-11-21, fourth pass): the other employer contributions, the réduction générale and the payroll taxes
Texts (Légifrance through the Internet Archive; `fr/law/*_wb.*`, sha256 in SHA256SUMS):
* **CSS art. D. 241-7** (version en vigueur depuis le 31 décembre 2023, décret n° 2023-1329; capture 2024-04-09, no later
  version found), I: "Coefficient = (T/0,6) × (1,6 × SMIC calculé pour un an/ rémunération annuelle brute-1)"; T "est fixée à
  0,3194" for employers under CCH L. 813-5 1° and "à 0,3234" under 2°; "arrondi à quatre décimales"; a
  coefficient above T is taken at T. II: SMIC for a
  year = 1 820 × the hourly SMIC. Declared contractual hours prorate this reference (II); omitted hours use 35 hours, subject to the employment-period and remuneration facts.
* **Décret n° 2025-318 du 4 avril 2025** (JORFTEXT000051430146, capture 2025-04-06), art. 1: 1° D. 241-1-2: the L. 241-2-1
  amount is "2,25 fois" the SMIC "applicable au 1er janvier 2025" (computed as in D. 241-7 II-IV); 3° D. 241-3-2:
  "3,3 fois" for L. 241-6-1;
  4° D. 241-6: the réduction's limit "1,6 fois ... applicable au 1er janvier 2025"; 5° a) in D. 241-7 I "0,3194" and "0,3234"
  become "0,3193" and "0,3233"; art. 5: 1° to 4° apply from 1 January 2025, **5° a) from 1 May 2025**. So T is 0,3194 for
  January to April and 0,3193 from May (pay evenly spread: 4/12 and 8/12 of the year's réduction), and the reduced maladie (7 %)
  and famille (3,45 %) rates run to 2,25 and 3,3 × 21 621,60 € = 48 648,60 € and 71 351,28 € (the model had them on the SMIC
  at 31.12.2023, as the CLEISS note printed: corrected here).
* **Décret n° 2024-951** art. 1, 1°: the SMIC "est porté à 11,88 euros l'heure" from 1.11.2024 (no other 2025 change read):
  SMIC calculé pour un an 21 621,60 €.
* **CCH art. L. 813-5** (FNAL, en vigueur depuis le 1.1.2020): "1° ... 0,1 % ... dans la limite du plafond ... pour les
  employeurs occupant moins de cinquante salariés"; "2° Pour les autres employeurs ... 0,5 %" on the whole pay.
* **AT/MP: declared convention.** The rate is fixed per establishment (CSS L. 242-5); the entity names none. The model uses the
  **taux net moyen national**, arrêté du 29 avril 2025 relatif à la tarification AT/MP pour 2025, art. 2: national average net rate
  2,12 %, which is URSSAF's published default when the establishment's rate is unknown
  (modele-social `établissement . taux ATMP`, default `taux collectif` -> `taux moyen`). A real employer's rate differs.
* **Code du travail D. 2135-34**: the L. 2135-10 II contribution is "0,016 %".
* **Code du travail L. 6331-1**: employer of fewer than eleven: "0,55 %"; **L. 6331-3**: of at least eleven: "1 %" (3000).
* **Code du travail L. 6241-1** (employers liable to corporation tax or taxed on BIC), **L. 6241-1-1 II**: taxe
  d'apprentissage "0,68 %" (L. 6241-2: part principale 0,59 % + solde 0,09 %); Alsace-Moselle 0,44 % not applied (3000).
* **Employer of a household's wages: declared convention.** The entity says nothing about the employer: the model takes a private
  employer of fewer than eleven employees (T 0,3194, FNAL 0,1 %, CFP 0,55 %), liable to the taxe d'apprentissage and to VAT on
  its turnover (so not to the taxe sur les salaires, CGI art. 231-1). A company entity uses its own headcount.
-/

namespace FrGlobal.Social
open TaxKernel TaxKernel.Global

/-- Plafond annuel de la sécurité sociale 2025: the monthly ceiling for 2025 is 3 925 € (CLEISS 2025 table, facts);
12 × 3 925 = 47 100, as `Compare.Fr.pass`. -/
def pss : Int := 47100
/-- CSS D. 241-7 II: SMIC calculé pour un an = 1 820 × 11,88 € (décret n° 2024-951; "applicable au 1er janvier 2025",
décret n° 2025-318 art. 1 5° b), in cents. -/
def smicAnCents : Int := 1820 * 1188
/-- D. 241-1-2 and D. 241-3-2 (décret n° 2025-318 art. 1 1°, 3°, from 1.1.2025): the reduced rates apply where the year's pay
does not exceed 2,25 (maladie) and 3,3 (famille) times the SMIC applicable au 1er janvier 2025 (48 648,60 € and 71 351,28 €),
in cents. The reduced rate applies to the WHOLE pay at or below the threshold and the full rate to the whole pay above it: a
cliff on the pay, not a marginal band (written by hand). -/
def maladieCliffCents : Int := 225 * smicAnCents / 100
def familleCliffCents : Int := 330 * smicAnCents / 100
def frMaladie (w : Int) : Int := w * (if w * 100 ≤ maladieCliffCents then 700 else 1300) / 10000
def frFamille (w : Int) : Int := w * (if w * 100 ≤ familleCliffCents then 345 else 525) / 10000
/-- CSS L. 137-40: "due par les employeurs privés et publics"; the employer health-contribution base.
Standing charge introduced by loi 2020-1576; rate/base retained for the 2025 and 2026 paths.
Official final AN text515: https://www.assemblee-nationale.fr/dyn/opendata/PRJLANR5L15BTA0515.html
Operative excerpt SHA256 716fb0e3f1016bca66286671ff63d6eb4315531d0e79c536b888b1334c0d5842. -/
def frCsa (w : Int) : Int := w * 30 / 10000
def frViePlaf (w : Int) : Int := min w pss * 855 / 10000
def frVieDeplaf (w : Int) : Int := w * 202 / 10000
/-- 4,05 % to 30 April, 4 % from 1 May 2025 (4 and 8 months of evenly paid pay), limit 4 plafonds. -/
def frChomage (w : Int) : Int := min w (4 * pss) * (4 * 405 + 8 * 400) / 120000
def frAgs (w : Int) : Int := min w (4 * pss) * 25 / 10000
def frT1 (w : Int) : Int := min w pss * 601 / 10000
def frT2 (w : Int) : Int := if w > pss then (min w (8 * pss) - pss) * 1457 / 10000 else 0
def frCet (w : Int) : Int := if w > pss then min w (8 * pss) * 21 / 10000 else 0

/-- CCH L. 813-5: FNAL 0,1 % within the plafond (employer of fewer than 50), 0,5 % on the whole pay (others). -/
def frFnal (big : Bool) (w : Int) : Int := if big then w * 50 / 10000 else min w pss * 10 / 10000
/-- AT/MP at the taux net moyen national (arrêté du 29 avril 2025, art. 2: 2,12 %): declared convention, the
establishment's own rate being unknown. -/
def frAtmp (w : Int) : Int := w * 212 / 10000
/-- Code du travail D. 2135-34: contribution au dialogue social 0,016 %. -/
def frDialogue (w : Int) : Int := w * 16 / 100000
/-- CSS D. 241-7 I: (T/0,6) × (1,6 × SMIC an / pay − 1), in ten-thousandths (T = tBp / 10 000), rounded to the nearest,
at most T, nil from 1,6 SMIC. -/
def rgCoef (tBp w : Int) : Int :=
  if w ≤ 0 then 0 else
  let num := tBp * (16 * smicAnCents - 1000 * w)
  let den := 6 * (100 * w)
  if num ≤ 0 then 0 else min tBp ((2 * num + den) / (2 * den))
/-- CSS L. 241-13 III: the réduction = the coefficient × the year's gross pay (to the nearest euro); T (tBp) for January to
April, T − 0,0001 from 1 May 2025 (décret n° 2025-318 art. 1 5° a, art. 5), the pay evenly spread over the year. -/
def frReduction (tBp w : Int) : Int := (4 * rgCoef tBp w * w + 8 * rgCoef (tBp - 1) w * w + 60000) / 120000
/-- CSS D. 241-7 II (2025): « corrigé à proportion de la durée de travail ...
inscrite à leur contrat de travail ... rapportée à celle correspondant à la durée légale ».
Code du travail L. 3121-27: « trente-cinq heures par semaine ». `hoursPerWeek`
means the weekly contractual duration throughout the annual pay period. -/
def rgCoefPartTime (tBp w hours : Int) : Int :=
  if w ≤ 0 then 0 else
  let smicPartCents := smicAnCents * hours / 35
  let num := tBp * (16 * smicPartCents - 1000 * w)
  let den := 6 * (100 * w)
  if num ≤ 0 then 0 else min tBp ((2 * num + den) / (2 * den))
def frReductionPartTime (tBp w hours : Int) : Int :=
  (4 * rgCoefPartTime tBp w hours * w + 8 * rgCoefPartTime (tBp - 1) w hours * w + 60000) / 120000

/-- CSSD241-7 II (2025)/IV (2026): « corrigé à proportion de la durée de travail ».
CT L3121-27: « trente-cinq heures par semaine ». Keep fractional contractual
hours as their exact JSON decimal ratio. Full-period constant duration only.
Official dated sources/hashes: jobs/ownfr/fractional_hours_sources.md. -/
def contractHoursRatio (a : Lean.Json) : Int × Int :=
  match (a.getObjVal? TaxKernel.K.«hoursPerWeek».name).toOption with
  | some (.num n) =>
    let scale : Nat := 10 ^ n.exponent
    let common := Nat.gcd n.mantissa.natAbs scale
    (n.mantissa / (common : Int), ((scale / common : Nat) : Int))
  | _ => (35, 1)

/-- CSSD241-7 II: proportional annual SMIC, without quantising the duration
or its annual SMIC to an integer hour or cent before coefficient rounding. -/
def rgCoefPartTimeRatio (tBp w hours scale : Int) : Int :=
  if w ≤ 0 || scale ≤ 0 then 0 else
  let num := tBp * (16 * smicAnCents * hours - 1000 * w * 35 * scale)
  let den := 6 * (100 * w) * 35 * scale
  if num ≤ 0 then 0 else min tBp ((2 * num + den) / (2 * den))

def frReductionPartTimeRatio (tBp w hours scale : Int) : Int :=
  (4 * rgCoefPartTimeRatio tBp w hours scale * w +
    8 * rgCoefPartTimeRatio (tBp - 1) w hours scale * w + 60000) / 120000

/-- Code du travail L. 6331-1 (fewer than eleven: 0,55 %), L. 6331-3 (at least eleven: 1 %). -/
def frCfp (big : Bool) (w : Int) : Int := w * (if big then 100 else 55) / 10000
/-- CT L. 6241-1-1 II, 2025 and 2026: « Le taux de la taxe d'apprentissage
est fixé à 0,68 % ». Ordinary annual levy; territorial and exemption facts are
handled by trainingLevy2025 and trainingLevy26. Official DILA LEGI copies:
https://echanges.dila.gouv.fr/OPENDATA/LEGI/ ; LEGIARTI000044981935
(2022-01-01 to 2025-02-16), SHA256
2f391ebe01e0808261150b1fdfd76386488e34c247320bcdef0d2e3325d6b469;
LEGIARTI000051227941 (from 2025-02-16), SHA256
a793ba0c38b1f025da07949c67782944c3d6483b0f195977e2ae240300d20d3d. -/
def frTa (w : Int) : Int := w * 68 / 10000

/-- The contributions and taxes that depend on the employer's headcount `n` (FT review, fourth pass). -/
def sized (n : Int) : List (String × (Int → Int) × Oecd × String) :=
  [("FNAL (contribution au Fonds national d'aide au logement)", frFnal (50 ≤ n), .sscEmployer, "CCH art. L. 813-5: 0,1 % within the plafond (fewer than 50 employees), 0,5 % on the whole pay (others)"),
   ("Accidents du travail et maladies professionnelles", frAtmp, .sscEmployer, "CSS L. 242-5; declared convention: taux net moyen national 2,12 % (arrêté du 29 avril 2025, art. 2), the establishment's rate being unknown"),
   ("Contribution au dialogue social", frDialogue, .sscEmployer, "Code du travail L. 2135-10 II, D. 2135-34: 0,016 %"),
   ("Réduction générale des cotisations patronales", (fun w => - frReduction (if 50 ≤ n then 3234 else 3194) w), .sscEmployer, "CSS L. 241-13; D. 241-7 I: (T/0,6) × (1,6 × SMIC an / pay − 1), 4 decimals, T 0,3194 to April and 0,3193 from May 2025 (0,3234 / 0,3233 from 50 employees; décret n° 2025-318 art. 1 5° a, art. 5); II: SMIC an 1 820 × 11,88 € (décret n° 2024-951)"),
   ("Contribution à la formation professionnelle", frCfp (11 ≤ n), .payroll, "Code du travail L. 6331-1: 0,55 % (fewer than eleven employees); L. 6331-3: 1 %"),
   ("Taxe d'apprentissage", frTa, .payroll, "Code du travail L. 6241-1-1 II: total annual levy 0,68 %; applicable territorial rate and exemptions handled by trainingLevy2025")]

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("Assurance maladie, maternité, invalidité, décès (part patronale)", frMaladie, .sscEmployer, "CSS art. L. 241-2, L. 241-2-1: 13 %, 7 % where the year's pay does not exceed 2,25 SMIC (applicable au 1.1.2025, D. 241-1-2) for employers within the réduction générale (CLEISS 2025)"),
   ("Allocations familiales (part patronale)", frFamille, .sscEmployer, "CSS art. L. 241-6, L. 241-6-1: 5,25 %, 3,45 % where the year's pay does not exceed 3,3 SMIC (applicable au 1.1.2025, D. 241-3-2) (CLEISS 2025)"),
   ("Contribution solidarité autonomie", frCsa, .sscEmployer, "CSS art. L. 137-40: 0,3 %; employer health-contribution base (2025)"),
   ("Assurance vieillesse plafonnée (part patronale)", frViePlaf, .sscEmployer, "CSS art. D. 242-4: 8,55 % dans la limite du plafond (3 925 EUR a month in 2025) (CLEISS 2025)"),
   ("Assurance vieillesse déplafonnée (part patronale)", frVieDeplaf, .sscEmployer, "CSS art. D. 242-4: 2,02 % sur la totalité du salaire (CLEISS 2025)"),
   ("Assurance chômage", frChomage, .sscEmployer, "Convention d'assurance chômage: 4,05 %, 4 % from 1 May 2025, limit 4 plafonds (CLEISS 2025)"),
   ("AGS (garantie des salaires)", frAgs, .sscEmployer, "Code du travail art. L. 3253-18: 0,25 %, limit 4 plafonds (CLEISS 2025)"),
   ("Retraite complémentaire Agirc-Arrco tranche 1 + CEG (part patronale)", frT1, .sscEmployer, "ANI Agirc-Arrco: 4,72 % + CEG 1,29 % to one plafond (CLEISS 2025)"),
   ("Retraite complémentaire Agirc-Arrco tranche 2 + CEG (part patronale)", frT2, .sscEmployer, "ANI Agirc-Arrco: 12,95 % + CEG 1,62 % from one to eight plafonds (CLEISS 2025)"),
   ("Contribution d'équilibre technique (part patronale)", frCet, .sscEmployer, "ANI Agirc-Arrco: CET 0,21 % where the pay exceeds the plafond, to eight plafonds (CLEISS 2025)")]

/-- Code du travail L6331-1,L6331-3,L6241-1,L6241-1-1 and CSSL133-10,
2025 texts read in official DILA LEGI XML:
https://echanges.dila.gouv.fr/OPENDATA/LEGI/ . Article identifiers:
LEGIARTI000044981927,000044981918,000044981935,000051227941,000029956107.
The annual model applies nearest-euro declaration rounding. For companies,
round the total declared levy base once, rather than each employee's average.
Headcount is the applicable statutory headcount; threshold-transition history
must already be resolved. Apprentice-pay and Alsace-Moselle facts are uniform.
The final exemption fact resolves L6241-1(III)/(IV), including monthly tests. -/
def trainingLevy2025 (g : CanonGlobal) (n : Int) (nm : String)
    (w : Int) (fallback : Int) : Int :=
  if g.year != 2025 then fallback else
  let apprentice := (g.raw.getObjValAs? Bool "frEmployerApprenticePay").toOption.getD false
  if nm == "Contribution à la formation professionnelle" then
    if n < 11 && apprentice then 0 else
    divR .halfUp (pos w * (if n < 11 then 55 else 100)) BP
  else if nm == "Taxe d'apprentissage" then
    if (n < 11 && apprentice) || (g.raw.getObjValAs? Bool "frApprenticeshipTaxExempt").toOption.getD false then 0 else
    let isAlsaceMoselle := (g.raw.getObjValAs? Bool "frEmployerAlsaceMoselle").toOption.getD false
    divR .halfUp (pos w * (if isAlsaceMoselle then 44 else 68)) BP
  else fallback

def trainingStatute2025 (g : CanonGlobal) (nm st : String) : String :=
  if g.year == 2025 && (nm == "Contribution à la formation professionnelle" || nm == "Taxe d'apprentissage") then
    st ++ ";2025:CT L6331-1/L6331-3,L6241-1/L6241-1-1,CSSL133-10;applicableheadcount,declaredapprenticepay/Alsace-Moselle/finalTAexemption;annualdeclaration roundednearestEUR,0.50up"
  else st

/-- CSSL133-10 (2015-01-01 onwards): social contributions and declared
bases are rounded to the nearest euro;0.50 counts as1. Official dated XML:
https://echanges.dila.gouv.fr/OPENDATA/LEGI/ , LEGIARTI000029956107.
Apply this to the six CSS/CASF contributions below at the existing annual
assessment granularity. For a company the contribution is rounded after
aggregation across equal annual pay; quotient/remainder preserves total pay.
Monthly payment timing and the rounding rules of other schemes are separate. -/
def socialNumerator2025 (nm : String) (w : Int) : Option Int :=
  let w := pos w
  if nm == "Assurance maladie, maternité, invalidité, décès (part patronale)" then
    some (w * (if w * 100 <= maladieCliffCents then 700 else 1300))
  else if nm == "Allocations familiales (part patronale)" then
    some (w * (if w * 100 <= familleCliffCents then 345 else 525))
  else if nm == "Contribution solidarité autonomie" then some (w * 30)
  else if nm == "Assurance vieillesse plafonnée (part patronale)" then some (min w pss * 855)
  else if nm == "Assurance vieillesse déplafonnée (part patronale)" then some (w * 202)
  else if nm == "Accidents du travail et maladies professionnelles" then some (w * 212)
  else none

def socialDeclaration2025 (g : CanonGlobal) (nm : String) (n w fallback : Int) : Int :=
  if g.year != 2025 || n <= 0 then fallback else
  -- CT D. 2135-34: "0,016 %"; L. 2135-15-1 II applies CSS collection rules.
  -- CSS L. 133-10: "arrondi à l'euro le plus proche", "0,50 ... pour 1".
  if nm == "Contribution au dialogue social" then divR .halfUp (pos w * 16) 100000 else
  let q := pos w / n
  let r := pos w % n
  match socialNumerator2025 nm q, socialNumerator2025 nm (q+1) with
  | some lo, some hi => divR .halfUp ((n-r)*lo+r*hi) BP
  | _, _ => fallback

def socialDeclarationStatute2025 (g : CanonGlobal) (nm st : String) : String :=
  if g.year == 2025 && nm == "Contribution au dialogue social" then
    "Code du travail D. 2135-34: 0,016 %; L. 2135-15-1 I-II (16 February 2025 onward), CSS L. 133-10: annual declared contribution rounded to nearest EUR, 0.50 up; whole payroll aggregated before rounding; monthly payments not represented"
  else
  if g.year == 2025 && (socialNumerator2025 nm 0).isSome then
    st ++ ";CSSL133-10:annualdeclaredcontribution nearestEUR,0.50up;companyaggregationbefore-rounding;monthlycashflownotrepresented"
  else st

/-- CCH L. 813-5 2°, in force in 2025 and 2026: « Pour les autres employeurs,
par application d'un taux de 0,5 % sur les revenus d'activité ». An explicitly
supplied services sector and applicable headcount of at least 50 select the
ordinary non-rural employer route. Unknown or mixed sectors keep the existing
unclassified-employer convention; threshold history must be resolved in the input. -/
def ordinaryServiceFnal (g : CanonGlobal) (i : Nat) : Bool :=
  let e := employerOf g i
  50 ≤ e.employees && e.sectors == some ["services"]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    (contribs ++ sized (max 1 (employerOf g i).employees)).map fun (nm, f, o, st) => -- CCH L. 813-5, CSS D. 241-7 I, CT L. 6331-1/3: headcount from supplied employer facts
      let ordinaryFnal := ordinaryServiceFnal g i && nm == "FNAL (contribution au Fonds national d'aide au logement)"
      let (contractHours, hoursScale) := contractHoursRatio (adultJson g i)
      let partTimeRelief := 0 < contractHours && contractHours < 35 * hoursScale &&
        nm == "Réduction générale des cotisations patronales"
      charge o nm a.wages id (fun x =>
        if ordinaryFnal then divR .halfUp (pos x * 50) BP
        else
          let fallback :=
            if partTimeRelief then
              if hoursScale == 1 then -(frReductionPartTime (if 50 ≤ (employerOf g i).employees then 3234 else 3194) x contractHours)
              else -(frReductionPartTimeRatio (if 50 ≤ (employerOf g i).employees then 3234 else 3194) x contractHours hoursScale)
            else if ordinaryServiceFnal g i && contractHours == 35 * hoursScale &&
                nm == "Réduction générale des cotisations patronales" then
              -- CSS D.241-7 I: « 0,3234 », then « 0,3233 » from 1 May 2025,
              -- for the same CCH L.813-5 2° employer already used for FNAL.
              -(frReduction 3234 x)
            else f x
          trainingLevy2025 g (max 1 (employerOf g i).employees) nm x (socialDeclaration2025 g nm 1 x fallback))
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := if ordinaryFnal then st ++ "; CCH L. 813-5 2°: supplied ordinary services employer with at least 50 employees, 0.5% of wages; CSS L. 133-10: nearest EUR"
                    else if partTimeRelief then st ++ "; CSS D. 241-7 II: annual SMIC corrected in proportion to contracted duration; CT L. 3121-27: 35 hours weekly"
                    else socialDeclarationStatute2025 g nm (trainingStatute2025 g nm st))

/-- Allocate whole-EUR payroll as evenly as possible without discarding its remainder.
CSS L. 241-13 III requires calculation "pour chaque salarié et pour chaque contrat
 de travail". This keeps the existing per-employee formula and rounding; it does
not infer actual employee pay, work duration or contribution eligibility. -/
def companyEmployeeTotal (f : Int → Int) (employees payroll : Int) : Int :=
  let n := max 1 employees
  let w := pos payroll
  let q := w / n
  let r := w % n
  (n - r) * f q + r * f (q + 1)

/-- On a company's payroll, spread evenly over its employees. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  (contribs ++ sized n).map fun (nm, f, o, st) =>
    charge o nm g.company.payroll id (fun _ => trainingLevy2025 g n nm g.company.payroll (socialDeclaration2025 g nm n g.company.payroll (if g.year == 2025 then companyEmployeeTotal f n g.company.payroll else n * f avg))) (event := "payroll") (level := .social)
      (statute := socialDeclarationStatute2025 g nm (trainingStatute2025 g nm st))

/-- CGI arts. 231 (1), (2 bis), (5), 1679 and 1679 A, headline 2025 salary tax.
DGFiP2502-NOT-SD2025 II.B: "comprise entre9 147EUR et18 259EUR";
https://www.impots.gouv.fr/sites/default/files/formulaires/2502-sd/2025/2502-sd_5241.pdf
SHA2565594dd62ec563ef38062d4c733d2560fe4df440b686c3c160a7234b776d4cdbd.
Statutory articles:
https://www.legifrance.gouv.fr/codes/id/LEGISCTA000006162539
https://www.legifrance.gouv.fr/codes/section_lc/LEGITEXT000006069577/LEGISCTA000006162906/2023-01-01/
BOI-TPS-TS-30 paragraphs 320, 360 and 560 establish the franchise, decote and
subsequent nonprofit abatement: https://bofip.impots.gouv.fr/bofip/6686-PGP.html .
Existing company flags explicitly supply the legal eligibility facts. Current
sales alone do not establish the preceding year's VAT position. -/
def salaryTax2025 (payroll : Int) (employees : Nat) (region : String) (nonprofit : Bool) : Int :=
  if employees == 0 then 0 else
  let n : Int := Int.ofNat employees
  let w := pos payroll
  -- DGFiP2502-NOT-SD2025,II.B.2: "Tous les calculs intermediaires et de report"
  -- use rounded amounts; formD0/D1/D2 are normal tax plus two majorations.
  let gross :=
    if ["guadeloupe", "martinique", "reunion"].contains region then divR .halfUp (295 * w) BP
    else if ["guyane", "mayotte"].contains region then divR .halfUp (255 * w) BP
    else divR .halfUp (425 * w) BP
      + divR .halfUp (425 * pos (min w (18259 * n) - 9147 * n)) BP
      + divR .halfUp (935 * pos (w - 18259 * n)) BP
  let relieved := if gross <= 1200 then 0 else
    if gross <= 2040 then gross - divR .halfUp (3 * (2040 - gross)) 4 else gross
  pos (relieved - (if nonprofit then 24041 else 0))

def salaryF : Family :=
  { name := "3000 taxe sur les salaires", covers := [.payroll],
    run := fun _ g _ =>
      if g.year != 2025 || g.entity != .company || g.company.employees == 0 ||
        !g.company.flags.contains "salaryTaxFullyLiable" then [] else
      let due := if g.company.flags.contains "salaryTaxExemptEmployer" then 0 else
        salaryTax2025 g.company.payroll g.company.employees g.company.region
          (g.company.flags.contains "salaryTaxNonprofitAbatement")
      [flatCharge .payroll "Taxe sur les salaires" due (event := "payroll") (level := .central)
        (statute := "CGI231,1679,1679A; DGFiP2502-SD/NOT-SD2025 II.B.2: annualwages2025, normal4.25% plus majorations4.25/9.35%, bands9147/18259; qualifyingDOM2.95/2.55%; declaration lines rounded nearestEUR,0.50up before addition and relief; franchise1200, roundeddecote to2040, qualifyingnonprofitabatement24041")] }

/-- Dated ACRE inputs for one metropolitan micro-enterprise created in the rule year.
CSSL131-6-4: granted eligibility, non-cumulation and three-year history are supplied
by the existing frMicroAcre fact. D131-6-1III: "reduite au prorata de la duree
 d'affiliation"; actual days in the365-day2025/2026 year are supplied separately
from the creation date. D131-6-1IV application and R131-3 qualifying-start conditions belong
to that granted eligibility. Missing or inconsistent facts do not select this path. -/
def hasMicroAcrePeriodFacts (j : Lean.Json) : Bool :=
  ["frMicroCreationDate", "frMicroAcreTurnover", "frMicroAffiliationDays"].any
    (fun key => (j.getObjVal? key).toOption.isSome)

def microAcrePeriodFacts (year : Nat) (j : Lean.Json) : Option (Int × Int × Int) :=
  if !(year == 2025 || year == 2026) ||
    !(["sales", "bic_services", "bnc_general", "bnc_cipav"].contains (TaxKernel.K.«frMicroActivity».str j)) then none else
  match isoYmd? (TaxKernel.K.«frMicroCreationDate».str j),
    (j.getObjValAs? Int "frMicroTurnover").toOption,
    (j.getObjValAs? Int "frMicroAcreTurnover").toOption,
    (j.getObjValAs? Int "frMicroAffiliationDays").toOption with
  | some (y, month, day), some ca, some eligibleCa, some days =>
    let remainingDays : Int := Int.ofNat (daysInYear y - (daysBeforeMonth (isLeapYear y) month + day - 1))
    if y != year || ca < 0 || eligibleCa < 0 || ca < eligibleCa || days < 1 || remainingDays < days then none else
    some (eligibleCa, days, if year == 2026 && month >= 7 then 75 else 50)
  | _, _, _, _ => none

/-- CSSD131-6-3I/II:50% before the1July2026 creation cohort,75% thereafter;
"arrondi au dixieme de pourcent superieur", retained L613-7 components and
PASS-equivalent turnover cap. D131-6-1III prorates the annual PASS. D613-4/6
are read separately for2025/2026; source XML and original words/hashes are in
owners/FR/ACRE_PERIOD_SOURCES.md. CSSL133-10 rounds the declared aggregate
once to nearest EUR; actual monthly/quarterly payment totals remain separate. -/
def microSocialPeriod (year : Nat) (ca : Int) (activity : String) (facts : Int × Int × Int) : Int :=
  let rate : Int := if activity == "sales" then 1230 else
    if activity == "bic_services" then 2120 else
    if activity == "bnc_general" then (if year == 2025 then 2460 else 2560) else 2320
  let incomePercent : Int := if activity == "sales" then 29 else if activity == "bic_services" then 50 else 66
  let retainedBp : Int := if year == 2025 then
    (if activity == "bnc_cipav" then 5960 else if activity == "bnc_general" then 4550 else 4620)
    else (if activity == "bnc_cipav" then 5770 else if activity == "bnc_general" then 4620 else 4335)
  let retainedRate := ((rate * retainedBp + 99999) / 100000) * 10
  let reduced := max (((rate * facts.2.2 + 999) / 1000) * 10) retainedRate
  let annualPass : Int := if year == 2025 then 47100 else 48060
  let eligibleIncome := min (facts.1 * incomePercent * 365) (annualPass * 100 * facts.2.1)
  divR .halfUp (pos ca * rate * incomePercent * 365 - (rate - reduced) * eligibleIncome) (BP * incomePercent * 365)

def microAcrePeriodStatute (year : Nat) : String :=
  s!"CSSL131-6-4,L613-7,D131-6-3,D131-6-1III/IV,R131-3; D613-4/6version{year}; dated granted ACRE:50%/75% payable fractions for creations before/from1July2026, retained components and upward0.1point rate rounding; PASS-equivalent cap prorated by actual affiliation days/365; eligible-period receipts supplied; CSSL133-10 annual-aggregate nearestEUR,0.50up"

def microAcrePeriodNote (year : Nat) (assessed : Bool) : String :=
  if assessed then s!"FR2300 ACRE{year}: granted eligibility, creation/reprise date, qualifying-period turnover and actual affiliation days are supplied facts; the annual ceiling is prorated by affiliation days/365. One annual aggregate is rounded; monthly/quarterly payments, prior-year creations and other years of the grant remain outside this path"
  else s!"FR2300 ACRE{year} unassessed: dated mode requires a supported activity, valid creation/reprise in the rule year, nonnegative qualifying-period turnover no greater than annual turnover, and actual affiliation days within the remaining calendar year; missing or inconsistent facts remain unassessed"

/-- Metropolitan micro-social assessment from CSSL613-7,D613-4 (2025 version),
L131-6-4 and D131-6-3. Primary DILA LEGI XML read at
https://echanges.dila.gouv.fr/OPENDATA/LEGI/ ; article IDs
LEGIARTI000048683570,000049624097,000048683671,000041968018.
Eligibility, activity and full-year ACRE entitlement are final supplied facts.
Turnover belongs to one micro-enterprise and is separate from legacy PIT income.
ACRE uses half the rate with the L613-7 retained CSG/CRDS/complementary-pension floor (D613-6), rounded upward to0.1percentagepoint, limited to turnover
corresponding to one2025PASS (47100EUR; CLEISS dated2025 ceiling3925monthly).
CSSL133-10 (2015onward): declared contributions round to nearestEUR, 0.50 up.
Monthly/quarterly timing is represented by one annual aggregate, including ACRE.
D131-6-3 II retains the PASS-equivalent turnover cap; excess receipts use the ordinary rate. -/
def microSocial2025 (turnover : Int) (activity : String) (acre : Bool) : Int :=
  let rate : Int := if activity == "sales" then 1230 else
    if activity == "bic_services" then 2120 else
    if activity == "bnc_general" then 2460 else 2320
  let incomePercent : Int := if activity == "sales" then 29 else
    if activity == "bic_services" then 50 else 66
  let ca := pos turnover
  if !acre then divR .halfUp (ca * rate) BP else
  -- L613-7 keeps CSG/CRDS and complementary pension in the global rate.
  -- D613-6 allocation shares: a/d29.7+16.5%, b34+25.6%, e32.5+13%.
  -- D131-6-3 rounds the resulting minimum upward to0.1percentagepoint.
  let retainedBp : Int := if activity == "bnc_cipav" then 5960 else
    if activity == "bnc_general" then 4550 else 4620
  let retainedRate := ((rate * retainedBp + 99999) / 100000) * 10
  let reduced := max (((rate + 19) / 20) * 10) retainedRate
  let reducedBase := min (ca * incomePercent) (47100 * 100)
  divR .halfUp (ca * rate * incomePercent - (rate - reduced) * reducedBase) (BP * incomePercent)

def microSocialF : Family :=
  { name := "2300 micro-social contributions", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2025 || g.entity == .company ||
        !(g.raw.getObjValAs? Bool "frMicroEligible").toOption.getD false then [] else
      let activity := (g.raw.getObjValAs? String "frMicroActivity").toOption.getD ""
      if !(["sales", "bic_services", "bnc_general", "bnc_cipav"].contains activity) then [] else
      let ca := (g.raw.getObjValAs? Int "frMicroTurnover").toOption.getD 0
      let acre := (g.raw.getObjValAs? Bool "frMicroAcre").toOption.getD false
      let dated := acre && hasMicroAcrePeriodFacts g.raw
      let facts := microAcrePeriodFacts g.year g.raw
      if dated && facts.isNone then [] else
      [charge .sscSelf "Micro-social contributions (including CSG/CRDS)" ca pos
        (fun b => if dated then microSocialPeriod g.year b activity (facts.getD (0, 0, 50)) else microSocial2025 b activity acre) (level := .social) (bearer := .entity)
        (statute := if dated then microAcrePeriodStatute g.year else if !acre then "CSSL613-7,D613-4version2025:12.3/21.2/24.6/23.2%; ordinary metropolitan micro-social; CSSL133-10 nearestEUR on supplied annual aggregate; monthly/quarterly timing and legacyPIT separate" else "CSSL613-7,D613-4version2025;L131-6-4,D131-6-3:12.3/21.2/24.6/23.2%; grantedfull-yearACRE50% withL613-7/D613-6retainedcomponents,roundedup0.1point withinPASS-equivalentturnover; CSSL133-10 nearestEUR on supplied annual aggregate; legacyPITseparate")] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some FrGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.payroll, .sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ salaryF.run args g prev }, microSocialF]

def absent : List Absent :=
  []

def notes : List String := ["FR 2200/3000: CLEISS table au 1er janvier 2025 (with the 1 May 2025 chômage change)", "FR 2200/3000 (FT review, fourth pass): FNAL, AT/MP, dialogue social, réduction générale (D. 241-7), CFP, taxe d'apprentissage; household wages: an employer of fewer than eleven, AT/MP at the taux net moyen national (declared conventions)"]

/-- CSS D. 241-7 II (2025) / IV (2026): «corrigé à proportion de la durée de
travail». Check consistency of the existing full-period reference for ordinary
cash pay plus the input's already-assessed employer housing. This does not infer
hours from pay or establish an illegal wage; absences, employment periods and
special wage rules need facts. Other benefit categories remain unclassified here.
The caller supplies the already-used year's statutory SMIC reference. -/
def payrollReferenceIssues (annualSmicCents : Int) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let suspect := g.household.adults.zipIdx.any fun (_, i) =>
    let a := adultJson g i
    -- D.241-7 II (2025)/IV (2026): the existing reference uses actual remuneration;
    -- employerHousingValue is the already-assessed remuneration input, not a property price.
    let gross := pos (TaxKernel.K.«wages».int a) + pos (TaxKernel.K.«employerHousingValue».int a)
    let otherBenefits := ["companyCarListPrice", "employerPensionContribution", "terminationPayment"].any
      (fun key => intField a key != 0)
    let invalidHours := match (a.getObjVal? TaxKernel.K.«hoursPerWeek».name).toOption with
      | some (.num n) => n.mantissa ≤ 0
      | some .null | none => false
      | _ => true
    let (hours, scale) := contractHoursRatio a
    0 < gross && !otherBenefits &&
      (invalidHours || 100 * gross * 35 * scale < annualSmicCents * hours)
  if suspect then
    ["FR employer reduction validity: ordinary annual cash pay plus assessed employer housing is below the full-period SMIC reference for the supplied contractual hours, or hoursPerWeek is invalid. Omitted hoursPerWeek uses 35 hours per week for each adult. The resulting reduction is conditional, not evidence that multiple full-time jobs represent one workload. Supply actual contractual hours (fractional hours accepted) and establish employment-period, absence or special-rule facts separately. This diagnostic does not infer hours from pay, determine a legal minimum wage, or change the computed tax amounts."]
  else []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["household wages read as paid by a private employer of fewer than eleven employees, liable to the taxe d'apprentissage and to VAT (no taxe sur les salaires), outside Alsace-Moselle (declared convention); AT/MP at the applicable year's taux net moyen national (declared convention); versement mobilité (11 or more, by locality), PEEC (50 or more), contribution supplémentaire à l'apprentissage (250 or more), APEC and prévoyance cadres not modelled; hoursPerWeek supplies contractual weekly duration, including fractional hours; omitted duration uses 35 hours; the reduction reference is prorated for declared contractual hours; the remaining annual-period and even-pay conventions require the employment facts"] else [])
  ++ (if g.year == 2025 then payrollReferenceIssues smicAnCents g else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then [if g.year == 2025 || g.year == 2026 then "company payroll allocated in whole EUR as evenly as possible, preserving the stated total; actual employee pay is not supplied" else "company payroll spread evenly over its employees"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 && !((g.year == 2025 || g.year == 2026) && g.company.flags.contains "salaryTaxFullyLiable") && g.company.sales.any (fun s => s.good == .financial || s.good == .insurance || s.good == .health || s.good == .education || s.good == .medicines) then ["taxe sur les salaires (CGI art. 231: employers not liable to VAT on at least 90 % of their turnover) not computed for a company with VAT-exempt sales; versement mobilité, PEEC and the contribution supplémentaire à l'apprentissage not modelled"] else [])
  ++ (if (g.year == 2025 || g.year == 2026) && g.entity == .company && g.company.flags.contains "salaryTaxFullyLiable" then ["taxe sur les salaires: salaryTaxFullyLiable declares full liability under CGI art.231 using prior-year VAT facts; equal full-year employee earnings. salaryTaxExemptEmployer declares a statutory employer exemption, including qualifying public bodies or prior-year turnover below CGI art.293 B limits. salaryTaxNonprofitAbatement declares art.1679 A eligibility. DOM region requires art.231(7) eligibility. Partial VAT liability, specific exempt remuneration and unequal employee pay are not represented; zero headcount cannot be computed."] else [])

  ++ (if g.year == 2025 && g.entity != .company && TaxKernel.K.«frMicroEligible».bool g.raw &&
      TaxKernel.K.«frMicroAcre».bool g.raw && hasMicroAcrePeriodFacts g.raw then
    [microAcrePeriodNote g.year (microAcrePeriodFacts g.year g.raw).isSome] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard frMaladie 30000 == 2100
#guard frMaladie 47174 == 3302
#guard frMaladie 47175 == 3302
#guard frMaladie 69190 == 8994
#guard frMaladie 200000 == 26000
#guard frFamille 30000 == 1035
#guard frFamille 47174 == 1627
#guard frFamille 47175 == 1627
#guard frFamille 69190 == 2387
#guard frFamille 200000 == 10500
#guard frCsa 30000 == 90
#guard frCsa 47174 == 141
#guard frCsa 47175 == 141
#guard frCsa 69190 == 207
#guard frCsa 200000 == 600
#guard frViePlaf 30000 == 2565
#guard frViePlaf 47174 == 4027
#guard frViePlaf 47175 == 4027
#guard frViePlaf 69190 == 4027
#guard frViePlaf 200000 == 4027
#guard frVieDeplaf 30000 == 606
#guard frVieDeplaf 47174 == 952
#guard frVieDeplaf 47175 == 952
#guard frVieDeplaf 69190 == 1397
#guard frVieDeplaf 200000 == 4040
#guard frChomage 30000 == 1205
#guard frChomage 47174 == 1894
#guard frChomage 47175 == 1894
#guard frChomage 69190 == 2779
#guard frChomage 200000 == 7567
#guard frAgs 30000 == 75
#guard frAgs 47174 == 117
#guard frAgs 47175 == 117
#guard frAgs 69190 == 172
#guard frAgs 200000 == 471
#guard frT1 30000 == 1803
#guard frT1 47174 == 2830
#guard frT1 47175 == 2830
#guard frT1 69190 == 2830
#guard frT1 200000 == 2830
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard frT2 30000 == 0
#guard frT2 47174 == 10
#guard frT2 47175 == 10
#guard frT2 69190 == 3218
#guard frT2 200000 == 22277
#guard frCet 30000 == 0
#guard frCet 47174 == 99
#guard frCet 47175 == 99
#guard frCet 69190 == 145
#guard frCet 200000 == 420
#guard rgCoef 3194 21374 == 3194
#guard rgCoef 3194 22029 == 3036
#guard rgCoef 3194 34594 == 0
#guard rgCoef 3194 30000 == 815
#guard frReduction 3194 22029 == 6688
#guard frReduction 3194 21374 == 6825
#guard frReduction 3194 40000 == 0
#guard frFnal false 113275 == 47
#guard frFnal true 113275 == 566
#guard frAtmp 113275 == 2401
#guard frDialogue 113275 == 18
#guard frCfp false 113275 == 623
#guard frCfp true 113275 == 1132
#guard frTa 113275 == 770  -- CT L. 6241-1-1 II: 113275 × 68 / 10000 = 770.

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salaryTax2025 20000 1 "" false == 920
#guard salaryTax2025 100000 1 "guadeloupe" false == 2950
#guard salaryTax2025 100000 1 "guyane" false == 2550
#guard salaryTax2025 10000 1 "" false == 0
#guard salaryTax2025 100000 1 "" true == 0

end FrGlobal.Social
