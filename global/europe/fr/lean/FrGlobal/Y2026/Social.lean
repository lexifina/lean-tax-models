import FrGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# FR 2026: employer social contributions (2200) and payroll taxes (3000) (y2026 S3, builder 2)

Research `y2026/research/fr.json` entries 13-24 and RESEARCH_ERRATA 2026-11-22 (fr 2200 RGDU, SMIC; fr 13 maladie, 14
famille), PASS 2026 48 060 € (arrêté du 22.12.2025, errata fr pit):
* maladie 13 % and allocations familiales 5,25 % on all pay: the taux réduits (CSS L. 241-2-1, L. 241-6-1) are gone
  from 2026, folded into the RGDU (D. 242-3; D. 241-3-1 as written by décret 2025-887) (A);
* CSA 0,3 % (CSS L. 137-40), vieillesse plafonnée 8,55 % within the PASS 2026, déplafonnée 2,11 % (D. 242-4) (A);
* RGDU, CSS L. 241-13 and D. 241-7 (décret 2025-887): C = Tmin + Tdelta × [(1/2) × (3 × SMIC annuel / rémunération
  annuelle brute − 1)]^P, Tmin 0,0200, Tdelta 0,3781 (FNAL 0,10 %, < 50 salariés) or 0,3821 (FNAL 0,50 %), P 1,75,
  rounded to 4 decimals, at most Tmin + Tdelta, nil from 3 SMIC; SMIC annuel retenu for all of 2026 = 1 820 × 12,02 =
  21 876,40 € (décret 2026-509; the 1.6.2026 SMIC is not used) (A). The power 1,75 is computed as u × √u × ⁴√u on
  integers scaled by 10²⁴ (Nat.sqrt), far below the 4-decimal rounding;
* FNAL 0,10 % within the PASS / 0,50 % (CCH L. 813-5; the rates D. 241-7 III's Tdelta is built on) (B);
* formation professionnelle 0,55 % / 1 %, taxe d'apprentissage 0,68 % unchanged (A).
AT/MP at the taux net moyen national 2026, 2,08 % (arrêté du 30 décembre 2025 relatif à la tarification des risques
AT/MP pour 2026, art. 2; Assurance Maladie, rapport annuel risques professionnels), as declared convention, the
establishment's own rate being unknown, and the contribution au dialogue social 0,016 % (Code du travail D. 2135-34),
charged as for 2025 (MF5; before, not charged: the RGDU at its maximum then exceeded the contributions it is imputed
on, CSS L. 241-13 I). Chômage, AGS, Agirc-Arrco and CET: CLEISS 1.1.2026 (builder 4, below). The 2025 family's name is
kept.
-/

namespace FrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global FrGlobal.Social

/-- Plafond annuel de la sécurité sociale 2026 (arrêté du 22.12.2025): 48 060 €. -/
def pss26 : Int := 48060
/-- D. 241-7 II, décret 2026-509: SMIC annuel retenu = 1 820 × 12,02 € (cents). -/
def smicAn26Cents : Int := 1820 * 1202

def maladie26 (w : Int) : Int := w * 1300 / 10000
def famille26 (w : Int) : Int := w * 525 / 10000
def viePlaf26 (w : Int) : Int := min w pss26 * 855 / 10000
def vieDeplaf26 (w : Int) : Int := w * 211 / 10000
def fnal26 (big : Bool) (w : Int) : Int := if big then w * 50 / 10000 else min w pss26 * 10 / 10000

/-- 10²⁴: the scale of the RGDU power. -/
def K : Nat := 10 ^ 24

/-- u^1,75 × 10²⁴ for u = num / den in [0, 1] (u × √u × ⁴√u, each root by `Nat.sqrt` at scale 10²⁴). -/
def pow175 (num den : Nat) : Nat :=
  let u := min K (num * K / den)
  let s := Nat.sqrt (u * K)
  let q := Nat.sqrt (s * K)
  u * s * q / (K * K)

/-- D. 241-7 I-III (2026): the RGDU coefficient in ten-thousandths for a year's pay `w` (euros); `tDelta` 3781 / 3821. -/
def rgduCoef (tDelta w : Int) : Int :=
  if w ≤ 0 then 0 else
  let num := 3 * smicAn26Cents - 100 * w
  if num ≤ 0 then 0 else
  let v : Int := pow175 num.toNat (200 * w).toNat
  200 + (2 * tDelta * v + (K : Int)) / (2 * (K : Int))

/-- CSS L. 241-13 III: the réduction = the coefficient × the year's gross pay, to the nearest euro. -/
def rgdu (tDelta w : Int) : Int := (2 * rgduCoef tDelta w * w + 10000) / 20000
/-- CSS D. 241-7 IV (2026): « corrigé à proportion de la durée de travail ...
inscrite à leur contrat de travail ... rapportée à celle correspondant à la durée légale ».
Code du travail L. 3121-27: « trente-cinq heures par semaine ». -/
def rgduCoefPartTime (tDelta w hours : Int) : Int :=
  if w ≤ 0 then 0 else
  let smicPartCents := smicAn26Cents * hours / 35
  let num := 3 * smicPartCents - 100 * w
  if num ≤ 0 then 0 else
  let v : Int := pow175 num.toNat (200 * w).toNat
  200 + (2 * tDelta * v + (K : Int)) / (2 * (K : Int))
def rgduPartTime (tDelta w hours : Int) : Int :=
  (2 * rgduCoefPartTime tDelta w hours * w + 10000) / 20000

/-- CSSD241-7 IV (2026): fractional contracted duration scales the January
benchmark exactly. The existing 4-decimal coefficient and annual rounding remain. -/
def rgduCoefPartTimeRatio (tDelta w hours scale : Int) : Int :=
  if w ≤ 0 || scale ≤ 0 then 0 else
  let num := 3 * smicAn26Cents * hours - 100 * w * 35 * scale
  if num ≤ 0 then 0 else
  let v : Int := pow175 num.toNat (200 * w * 35 * scale).toNat
  200 + (2 * tDelta * v + (K : Int)) / (2 * (K : Int))

def rgduPartTimeRatio (tDelta w hours scale : Int) : Int :=
  (2 * rgduCoefPartTimeRatio tDelta w hours scale * w + 10000) / 20000


/-- AT/MP at the taux net moyen national 2026 (arrêté du 30 décembre 2025, art. 2: 2,08 %): declared convention. -/
def frAtmp26 (w : Int) : Int := w * 208 / 10000

def sized26 (n : Int) : List (String × (Int → Int) × Oecd × String) :=
  [("FNAL (contribution au Fonds national d'aide au logement)", fnal26 (50 ≤ n), .sscEmployer, "CCH art. L. 813-5: 0,1 % within the PASS 2026 (48 060 €) under 50 employees, 0,5 % on all pay from 50 (rates as in D. 241-7 III 2026; B)"),
   ("Accidents du travail et maladies professionnelles", frAtmp26, .sscEmployer, "CSS L. 242-5; declared convention: taux net moyen national 2,08 % (arrêté du 30 décembre 2025 relatif à la tarification AT/MP pour 2026, art. 2), the establishment's rate being unknown"),
   ("Contribution au dialogue social", frDialogue, .sscEmployer, "Code du travail L. 2135-10 II, D. 2135-34: 0,016 % (unchanged 2026)"),
   ("Réduction générale dégressive unique des cotisations patronales (RGDU)", (fun w => - rgdu (if 50 ≤ n then 3821 else 3781) w), .sscEmployer, "CSS L. 241-13; D. 241-7 (décret 2025-887): Tmin 0,0200 + Tdelta 0,3781 / 0,3821 × [(1/2)(3 × 21 876,40 / pay − 1)]^1,75, 4 decimals, nil from 3 SMIC (SMIC 1.1.2026, décret 2026-509)"),
   ("Contribution à la formation professionnelle", frCfp (11 ≤ n), .payroll, "Code du travail L. 6331-1: 0,55 % (fewer than eleven employees), L. 6331-3: 1 % (unchanged 2026)"),
   ("Taxe d'apprentissage", frTa, .payroll, "Code du travail L. 6241-1, L. 6241-1-1 II: 0,68 % (unchanged 2026)")]

/-! Assurance chômage, AGS, Agirc-Arrco T1 / T2 + CEG and CET for 2026 (builder 4; research reviewer H errata, A): CLEISS
table au 1er janvier 2026: chômage 4 % (the rate from 1.5.2025, all of 2026), AGS 0,25 % (both to 4 PASS), T1 4,72 % +
CEG 1,29 % to one PASS, T2 12,95 % + CEG 1,62 % from one to eight PASS, CET 0,21 % where the pay exceeds the PASS, to
eight PASS; the limits on the PASS 2026 (48 060 EUR). -/
def chomage26 (w : Int) : Int := min w (4 * pss26) * 400 / 10000
def ags26 (w : Int) : Int := min w (4 * pss26) * 25 / 10000
def t1_26 (w : Int) : Int := min w pss26 * 601 / 10000
def t2_26 (w : Int) : Int := if w > pss26 then (min w (8 * pss26) - pss26) * 1457 / 10000 else 0
def cet26 (w : Int) : Int := if w > pss26 then min w (8 * pss26) * 21 / 10000 else 0

def contribs26 : List (String × (Int → Int) × Oecd × String) :=
  [("Assurance maladie, maternité, invalidité, décès (part patronale)", maladie26, .sscEmployer, "CSS art. D. 242-3: 13 % on all pay; taux réduit of L. 241-2-1 gone from 2026 (folded into the RGDU)"),
   ("Allocations familiales (part patronale)", famille26, .sscEmployer, "CSS art. D. 241-3-1 (décret 2025-887, periods from 1.1.2026): 5,25 % on all pay; L. 241-6-1 gone"),
   ("Contribution solidarité autonomie", frCsa, .sscEmployer, "CSS art. L. 137-40: 0,3 %; employer health-contribution base (2026)"),
   ("Assurance vieillesse plafonnée (part patronale)", viePlaf26, .sscEmployer, "CSS art. D. 242-4: 8,55 % within the PASS 2026 (48 060 €)"),
   ("Assurance vieillesse déplafonnée (part patronale)", vieDeplaf26, .sscEmployer, "CSS art. D. 242-4: 2,11 % on all pay (2026)"),
   ("Assurance chômage", chomage26, .sscEmployer, "Convention d'assurance chômage: 4 % (from 1 May 2025, all of 2026), limit 4 plafonds (CLEISS au 1er janvier 2026, PASS 48 060)"),
   ("AGS (garantie des salaires)", ags26, .sscEmployer, "Code du travail art. L. 3253-18: 0,25 %, limit 4 plafonds (CLEISS au 1er janvier 2026, PASS 48 060)"),
   ("Retraite complémentaire Agirc-Arrco tranche 1 + CEG (part patronale)", t1_26, .sscEmployer, "ANI Agirc-Arrco: 4,72 % + CEG 1,29 % to one plafond (CLEISS au 1er janvier 2026, PASS 48 060)"),
   ("Retraite complémentaire Agirc-Arrco tranche 2 + CEG (part patronale)", t2_26, .sscEmployer, "ANI Agirc-Arrco: 12,95 % + CEG 1,62 % from one to eight plafonds (CLEISS au 1er janvier 2026, PASS 48 060)"),
   ("Contribution d'équilibre technique (part patronale)", cet26, .sscEmployer, "ANI Agirc-Arrco: CET 0,21 % where the pay exceeds the plafond, to eight plafonds (CLEISS au 1er janvier 2026, PASS 48 060)")]

/-- Seat Q2, 2026-11-26 (code audit 3, qa3): the conditions of the two training levies are standing texts, in force
in 2026 as in 2025 (official DILA LEGI XML held in `othertax/ot2/sources/fr_primary_payroll_legi/`: Code du travail
L. 6331-1 "L'employeur de moins de onze salariés ... 0,55 %", "Les rémunérations versées aux apprentis sont exonérées"
and L. 6331-3 "au moins onze salariés ... 1 %", both 2022-01-01 to 2999-01-01; L. 6241-1-1 "0,68 %", "0,44 % ...
Bas-Rhin, du Haut-Rhin et de la Moselle", apprentices' pay of employers of fewer than eleven exempt, 2025-02-16 to
2999-01-01; CSS L. 133-10 rounding to the nearest euro, 2015-01-01 to 2999-01-01). The 2026 key therefore runs the
rule the 2025 key runs (`FrGlobal.Social.trainingLevy2025`, which reads only the facts and the year); every other
2026 contribution keeps its own 2026 figure (`fallback`). -/
def trainingLevy26 (g : CanonGlobal) (n : Int) (nm : String) (w : Int) (fallback : Int) : Int :=
  FrGlobal.Social.trainingLevy2025 { g with year := 2025 } n nm w fallback

def trainingStatute26 (nm st : String) : String :=
  if nm == "Contribution à la formation professionnelle" || nm == "Taxe d'apprentissage" then
    st ++ "; 2026: CT L. 6331-1 / L. 6331-3, L. 6241-1-1, CSS L. 133-10 (standing texts); applicable headcount, declared apprentice pay / Alsace-Moselle / final TA exemption; annual declaration rounded to the nearest euro, 0.50 up"
  else st

/-- CSS L. 133-10 (standing text from 2015-01-01): "arrondi à l'euro le plus
proche", with "0,50 ... comptée pour 1". CLEISS, au 1er janvier 2026, reads
CSA "0,3% ... totalité du salaire", old age "8,55% ... 4 005 €" monthly and
"2,11% ... totalité du salaire" (CSS D. 242-4; CSA: CSS L. 137-40).
CNAV circular 2026-01 confirms the annual ceiling 48 060 EUR.
For 2026, CSS D. 242-3: "13 % ... sur la totalité des rémunérations";
D. 241-3-1: "5,25 %", for activity periods from "1er janvier 2026".
Held DILA articles L. 241-2-1 and L. 241-6-1 both record ABROGE and
DATE_FIN 2026-01-01 (loi 2025-199 art. 18). These two ordinary employer
contributions use the same declaration rounding; RGDU stays separate. Source hashes,
URLs and conditions are in global/owners/FR/SOURCES.md. Keep fractions through
the existing annual declaration; for a company preserve total payroll when
spreading it evenly over employees. Other schemes retain their own arithmetic. -/
def socialNumerator26 (nm : String) (w : Int) : Option Int :=
  let w := pos w
  if nm == "Assurance maladie, maternité, invalidité, décès (part patronale)" then some (w * 1300)
  else if nm == "Allocations familiales (part patronale)" then some (w * 525)
  else if nm == "Contribution solidarité autonomie" then some (w * 30)
  else if nm == "Assurance vieillesse plafonnée (part patronale)" then some (min w pss26 * 855)
  else if nm == "Assurance vieillesse déplafonnée (part patronale)" then some (w * 211)
  -- CLEISS 2026: "Chômage ... 4 %", "AGS ... 0,25%", "16 020 €" monthly.
  else if nm == "Assurance chômage" then some (min w (4 * pss26) * 400)
  else if nm == "AGS (garantie des salaires)" then some (min w (4 * pss26) * 25)
  else none

def socialDeclaration26 (nm : String) (n w fallback : Int) : Int :=
  if n <= 0 then fallback else
  -- CT D. 2135-34: "0,016 %"; L. 2135-15-1 II applies CSS collection rules.
  -- CSS L. 133-10: "arrondi à l'euro le plus proche", "0,50 ... pour 1".
  if nm == "Contribution au dialogue social" then divR .halfUp (pos w * 16) 100000 else
  -- CCH L. 813-5 / L. 813-7 and CSS L. 133-10: ordinary FNAL declaration.
  -- Retain existing non-agricultural employer scope and equal-pay annual base.
  if nm == "FNAL (contribution au Fonds national d'aide au logement)" then
    divR .halfUp (if n < 50 then min (pos w) (pss26 * n) * 10 else pos w * 50) BP
  else
  let q := pos w / n
  let r := pos w % n
  match socialNumerator26 nm q, socialNumerator26 nm (q + 1) with
  | some lo, some hi => divR .halfUp ((n - r) * lo + r * hi) BP
  | _, _ => fallback

def socialDeclarationStatute26 (nm st : String) : String :=
  if nm == "FNAL (contribution au Fonds national d'aide au logement)" then
    st ++ "; CCH L. 813-7, CSS L. 133-10: annual declared contribution rounded to nearest EUR, 0.50 up; ordinary non-agricultural employer, equal-pay company base aggregated before rounding; monthly payments and threshold-crossing history not represented"
  else
  if nm == "Assurance chômage" || nm == "AGS (garantie des salaires)" then
    st ++ "; CT L. 3253-18 / L. 5422-16, CSS L. 133-10: annual declared contribution rounded to nearest EUR, 0.50 up; equal-pay company base aggregated before rounding; monthly payments and special rates not represented"
  else
  if nm == "Contribution au dialogue social" then
    "Code du travail D. 2135-34: 0,016 %; L. 2135-15-1 I-II (16 February 2025 onward), CSS L. 133-10: annual declared contribution rounded to nearest EUR, 0.50 up; whole payroll aggregated before rounding; monthly payments not represented"
  else
  if (socialNumerator26 nm 0).isSome then
    st ++ "; CSS L. 133-10: annual declared contribution rounded to nearest EUR, 0.50 up; company payroll aggregated before rounding; monthly payments not represented"
  else st

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    (contribs26 ++ sized26 (max 1 (employerOf g i).employees)).map fun (nm, f, o, st) => -- CCH L. 813-5, CSS D. 241-7 I, CT L. 6331-1/3: headcount from supplied employer facts
      let ordinaryFnal := ordinaryServiceFnal g i && nm == "FNAL (contribution au Fonds national d'aide au logement)"
      let (contractHours, hoursScale) := contractHoursRatio (adultJson g i)
      let partTimeRelief := 0 < contractHours && contractHours < 35 * hoursScale &&
        nm == "Réduction générale dégressive unique des cotisations patronales (RGDU)"
      charge o nm a.wages id (fun x =>
        if ordinaryFnal then socialDeclaration26 nm 50 x (fnal26 true x)
        else
          let fallback :=
            if partTimeRelief then
              if hoursScale == 1 then -(rgduPartTime (if 50 ≤ (employerOf g i).employees then 3821 else 3781) x contractHours)
              else -(rgduPartTimeRatio (if 50 ≤ (employerOf g i).employees then 3821 else 3781) x contractHours hoursScale)
            else if ordinaryServiceFnal g i && contractHours == 35 * hoursScale &&
                nm == "Réduction générale dégressive unique des cotisations patronales (RGDU)" then
              -- CSS D.241-7 III: « Tdelta = 0,3821 » for CCH L.813-5 2°;
              -- use the same ordinary employer classification as FNAL.
              -(rgdu 3821 x)
            else f x
          trainingLevy26 g (max 1 (employerOf g i).employees) nm x (socialDeclaration26 nm 1 x fallback))
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := if ordinaryFnal then st ++ "; CCH L. 813-5 2°: supplied ordinary services employer with at least 50 employees, 0.5% of wages; CSS L. 133-10: nearest EUR"
                    else if partTimeRelief then st ++ "; CSS D. 241-7 IV: annual SMIC corrected in proportion to contracted duration; CT L. 3121-27: 35 hours weekly"
                    else socialDeclarationStatute26 nm (trainingStatute26 nm st))

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  (contribs26 ++ sized26 n).map fun (nm, f, o, st) =>
    charge o nm g.company.payroll id (fun _ => trainingLevy26 g n nm g.company.payroll (socialDeclaration26 nm n g.company.payroll (companyEmployeeTotal f n g.company.payroll))) (event := "payroll") (level := .social)
      (statute := socialDeclarationStatute26 nm (trainingStatute26 nm st))

set_option linter.unusedVariables false in
/-- DGFiP2502-NOT-SD2026 (wages2026, balance15Jan2027), CGI231/1679/1679A:
"comprise entre9 229EUR et18 423EUR"; normal4.25%, majorations4.25/9.35%;
"franchise(1 200EUR) ...abattement ...24 256EUR".
https://www.impots.gouv.fr/sites/default/files/formulaires/2502-sd/2026/2502-sd_5582.pdf
SHA2564bac46fc03c5979cedcc6d27e380db8d7eb580b6398d2a63ad997b4259237a5b.
Prior-yearVAT facts declared byexistingflags. -/
def salaryTax26 (payroll : Int) (employees : Nat) (region : String) (nonprofit : Bool) : Int :=
  if employees == 0 then 0 else
  let n : Int := Int.ofNat employees
  let w := pos payroll
  -- DGFiP2502-NOT-SD2026,II.B.2: "Tous les calculs intermediaires et de report"
  -- use rounded amounts; formD0/D1/D2 are normal tax plus two majorations.
  let gross :=
    if ["guadeloupe", "martinique", "reunion"].contains region then divR .halfUp (295 * w) BP
    else if ["guyane", "mayotte"].contains region then divR .halfUp (255 * w) BP
    else divR .halfUp (425 * w) BP
      + divR .halfUp (425 * pos (min w (18423 * n) - 9229 * n)) BP
      + divR .halfUp (935 * pos (w - 18423 * n)) BP
  let relieved := if gross <= 1200 then 0 else
    if gross <= 2040 then gross - divR .halfUp (3 * (2040 - gross)) 4 else gross
  pos (relieved - (if nonprofit then 24256 else 0))

def salaryF26 : Family :=
  { name := "3000 taxe sur les salaires", covers := [.payroll],
    run := fun _ g _ =>
      if g.entity != .company || g.company.employees == 0 ||
        !g.company.flags.contains "salaryTaxFullyLiable" then [] else
      let due := if g.company.flags.contains "salaryTaxExemptEmployer" then 0 else
        salaryTax26 g.company.payroll g.company.employees g.company.region
          (g.company.flags.contains "salaryTaxNonprofitAbatement")
      [flatCharge .payroll "Taxe sur les salaires" due (event := "payroll") (level := .central)
        (statute := "CGI231,1679,1679A; DGFiP2502-SD/NOT-SD2026 II.B.2: annualwages2026, normal4.25% plus majorations4.25/9.35%, bands9229/18423; qualifyingDOM2.95/2.55%; declaration lines rounded nearestEUR,0.50up before addition and relief; franchise1200, roundeddecote to2040, qualifyingnonprofitabatement24256")] }

/-- Metropolitan ordinary micro-social regime, CSSL613-7/D613-4.
DILA LEGIARTI000052218738, effective2026-01-01, decret2025-943 art2:
a "12,3 %", b "23,2 %", d "21,2 %", e "25,6 %".
https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000052218738
SHA256 e5b689e3acfb05db1c464852f689945607936f1529ed543c4f0fac5616301cb8.
The replaced prospective26.1% text never governed2026.
CSSL133-10 (2015onward): "arrondi a l'euro le plus proche"; "0,50 ... pour1".
The existing annual aggregate represents one declaration; actual monthly/quarterly
payment totals require period receipts. Eligibility/activity are existing supplied
facts; legacy net-profit PIT remains separate. Dated ACRE uses microAcrePeriodFacts/microSocialPeriod from FrGlobal.Social:
D131-6-3 changes for creations/reprises from2026-07-01; actual affiliation duration
and qualifying-period receipts are required. Missing facts remain unassessed. -/
def microSocialRate26 (activity : String) : Int :=
  if activity == "sales" then 1230 else
  if activity == "bic_services" then 2120 else
  if activity == "bnc_general" then 2560 else
  if activity == "bnc_cipav" then 2320 else 0

def microSocialF26 : Family :=
  { name := "2300 micro-social contributions", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2026 || g.entity == .company ||
        !TaxKernel.K.«frMicroEligible».bool g.raw then [] else
      let activity := TaxKernel.K.«frMicroActivity».str g.raw
      if !(["sales", "bic_services", "bnc_general", "bnc_cipav"].contains activity) then [] else
      let ca := TaxKernel.K.«frMicroTurnover».int g.raw
      let acre := TaxKernel.K.«frMicroAcre».bool g.raw
      let facts := microAcrePeriodFacts g.year g.raw
      if acre && facts.isNone then [] else
      [charge .sscSelf "Micro-social contributions (including CSG/CRDS)" ca pos
        (fun b => if acre then microSocialPeriod g.year b activity (facts.getD (0, 0, 50)) else divR .halfUp (pos b * microSocialRate26 activity) BP)
        (level := .social) (bearer := .entity)
        (statute := if acre then microAcrePeriodStatute g.year else "CSSL613-7,D613-4version2026-01-01(decret2025-943):12.3/21.2/25.6/23.2%; ordinary metropolitan micro-social, noACRE; CSSL133-10 nearestEUR on supplied annual aggregate; monthly/quarterly timing and legacyPIT separate")] }

def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g ++ salaryF26.run args g prev }]

set_option linter.unusedVariables false in
def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  FrGlobal.Social.unsupported args g
  ++ FrGlobal.Social.payrollReferenceIssues smicAn26Cents g
  ++ (if g.entity != .company && TaxKernel.K.«frMicroEligible».bool g.raw then
    ["FR2300 micro-social: final eligibility and activity inputs describe one metropolitan enterprise without the minimum-contribution election; annual turnover is aggregated once, actual monthly/quarterly receipts and mixed/special activities are not represented; legacy PIT profit is a separate input"] ++
    (if TaxKernel.K.«frMicroAcre».bool g.raw then
      [microAcrePeriodNote g.year (microAcrePeriodFacts g.year g.raw).isSome] else []) else [])

-- Guards (PATTERN.md § 7). RGDU at the SMIC: u = 1, C = 0,0200 + 0,3781 = 0,3981 (the 2026 maximum); 0,4021 from 50
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rgduCoef 3781 21876 == 3981 && rgduCoef 3821 21876 == 4021
-- 2 SMIC (43 752,80 €): u = (1/2)(3/2 − 1) = 0,25, 0,25^1,75 = 0,088388; C = 0,0200 + 0,3781 × 0,088388 = 0,0534
#guard rgduCoef 3781 43753 == 534
-- nil from 3 SMIC (65 629,20 €): just below, about Tmin; at and above, 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rgduCoef 3781 65629 == 200 && rgduCoef 3781 65630 == 0
-- 2025 réduction générale at 43 243 € was nil (above 1,6 SMIC 2025); the 2026 RGDU is not: the year boundary
#guard frReduction 3194 43243 == 0 && rgdu 3781 43243 > 0
-- maladie 13 % from the first euro (2025: 7 % up to 2,25 SMIC): 30 000 € -> 3 900 (2025: 2 100)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard maladie26 30000 == 3900 && frMaladie 30000 == 2100
-- famille 5,25 % (2025: 3,45 % up to 3,3 SMIC): 30 000 € -> 1 575 (2025: 1 035)
#guard famille26 30000 == 1575 && frFamille 30000 == 1035
-- PASS 47 100 -> 48 060: vieillesse plafonnée on 60 000 € = 4 109 (2025: 4 027); déplafonnée 2,02 -> 2,11 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard viePlaf26 60000 == 4109 && frViePlaf 60000 == 4027 && vieDeplaf26 60000 == 1266 && frVieDeplaf 60000 == 1212

-- chômage 4 % / AGS / Agirc-Arrco on 60 000 EUR with the PASS 2026 48 060 (2025: PASS 47 100, chômage 4,05/4 % blend)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard chomage26 60000 == 2400 && frChomage 60000 == 2410
#guard ags26 60000 == 150 && t1_26 60000 == 2888 && frT1 60000 == 2830
#guard t2_26 60000 == 1739 && frT2 60000 == 1879 && cet26 60000 == 126 && cet26 48060 == 0
-- top limits: 4 PASS = 192 240 and 8 PASS = 384 480
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard chomage26 500000 == 7689 && t2_26 500000 == (384480 - 48060) * 1457 / 10000

end FrGlobal.Y2026.Social
