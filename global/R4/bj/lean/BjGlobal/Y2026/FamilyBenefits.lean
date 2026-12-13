import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Benin 2026: CNSS family allowances (`allocations familiales`)

Official statutory basis (tax year 2026, national level — Republic of Benin):
* **Loi n° 98-019 du 21 mars 2003 portant Code de sécurité sociale en République du Bénin**
  (`https://sgg.gouv.bj/doc/loi-98-019/download`; held official copy
  `exchange/law/BJ/bj_social_98019_adj12.pdf`, SHA-256
  `b1ca0340a962bd46ffc22d8f7144cc4405cbf4335d80665c6d2944d72c822ac6`):
  - **Art. 40** (non-cumulation): « Lorsque le père et la mère d'un enfant peuvent prétendre
    chacun de son côté aux prestations familiales soit à la charge du régime de sécurité
    sociale, soit à la charge du budget d'une collectivité publique, celles-ci sont établies et
    liquidées au nom de celui qui bénéficie des prestations les plus avantageuses. Aucun cumul
    n'est admis. »
  - **Art. 43–44**: « Les allocations familiales sont attribuées aux travailleurs pour chacun
    des enfants à charge tels qu'ils sont définis aux articles 114 et 115 de la présente loi et
    pour compter de leur date de naissance. »
  - **Art. 45**: « Le droit aux allocations familiales est subordonné à la justification par le
    travailleur d'une activité salariée de 18 jours ou de 120 heures dans le mois. »
  - **Art. 46**: « Le taux, les modalités de liquidation et de paiement des allocations
    familiales sont fixés par décret pris en conseil des ministres. »
  - **Art. 114**: « Est considéré comme enfant à charge, l'enfant âgé de 0 à 21 ans lorsqu'il
    est placé en apprentissage ou s'il poursuit ses études ou si, par suite d'infirmité ou de
    maladie incurable, il est dans l'impossibilité de se livrer à un travail salarié. »
  - **Art. 115 (1)**: dependent child supported by the insured and « résidant au Bénin ou dans
    un pays ayant un accord de réciprocité avec le Bénin ».
  - **Art. 116**: « Le versement des pensions, des rentes, ou des allocations familiales,
    s'effectue par trimestre ou par mois à terme échu. »
* **Décret n° 2014-786 du 31 décembre 2014 portant relèvement du taux des allocations familiales
  du régime de la Caisse Nationale de Sécurité sociale**
  (`https://sgg.gouv.bj/doc/decret-2014-786/download`, in force in 2026 per CNSS Bénin
  `https://www.cnss.bj/les-allocations-familiales/`):
  - **Art. 1er**: « Le taux mensuel des allocations familiales du régime général de sécurité
    sociale géré par la Caisse Nationale de Sécurité Sociale est fixé à deux mille cinq cents
    (2.500) francs CFA par enfant ouvrant droit aux prestations familiales de ce régime. »
  - **Art. 2**: payable from 1 January 2014; unchanged in 2026.
* **Décret n° 2022-692 du 07 décembre 2022 portant relèvement du salaire minimum
  interprofessionnel garanti (SMIG)** (`https://sgg.gouv.bj/doc/decret-2022-692/`,
  `https://sgg.gouv.bj/cm/2022-12-07`, effective 1 January 2023 and unchanged in 2026):
  - « fixer le salaire minimum interprofessionnel garanti (SMIG) à 52.000 FCFA pour compter du
    1er janvier 2023 ».
* **Décret n° 1968-341 du 31 octobre 1968** (`https://sgg.gouv.bj/doc/decret-1968-341/`) and
  official CNSS Bénin guidance (`https://www.cnss.bj/les-allocations-familiales/`,
  `https://www.cnss.bj/prestations-familiales/`, current in 2026):
  - « Avoir travaillé 18 jours ou 120 heures par mois et perçu comme salaire au moins le SMIG »
  - « Avoir des enfants à charge âgés de 0 à 21 ans au maximum »
  - « Le nombre d'enfants ouvrant droit aux allocations familiales est fixé à 6 au maximum,
    mais remplaçable progressivement en cas de majorité ou décès »
  - « Les allocations familiales se paient à terme échu et par trimestre au taux de 2500 FCFA
    par mois et par enfant. »
* **CGI 2026, Art. 120 (2)** (held copy `exchange/law/BJ/bj_resume26.pdf`):
  - « Sont affranchies de l'impôt : ... 2) les allocations familiales, allocations d'assistance
    et majorations de salaires ou d'indemnités à caractère de prestation de sécurité sociale. »
  - Exempt from ITS (no PIT modification).

Conditions matrix:
- Salaried worker earning ≥ monthly SMIG (52,000 XOF/month × `monthsPaid`): **modelled**
  (`adults[].wages`, `adults[].monthsPaid` defaulting to 12; CNSS `w5Contrib` defaulting to `true`).
- Dependent child age 0–21 (Art. 114): **modelled** (`age < 6` unconditional; `6 ≤ age < 18`
  school-age default unless `student = false` / `inEducation = false` and not `apprentice` /
  `disabled`; `18 ≤ age ≤ 21` via `student` / `inEducation` / `apprentice` / `disabled` flags).
- 6-child cap (Décret n° 1968-341; CNSS): **modelled** (`maxChildren = 6`).
- Non-cumulation between parents (Art. 40): **modelled** (`max` qualifying months across adults).
- Residence in Benin (Art. 115 (1)): **input flag** (`nonResident` / `resident`, default resident).
- 18 days / 120 hours monthly activity (Art. 45), 6 months continuous salaried service
  (CNSS `prestations-familiales`), quarterly medical/school/apprenticeship/disability
  certificates, Art. 47 full-scholarship / ≥ 50% SMIG apprentice exclusion, foreign reciprocal
  agreement residence: **not modelled**.
-/

namespace BjGlobal.Y2026.FamilyBenefits
open Lean TaxKernel TaxKernel.Global

/-- Décret n° 2014-786 du 31 décembre 2014, Art. 1er: 2,500 XOF per child per month (2026). -/
def monthlyRate : Int := 2500

/-- Décret n° 2022-692 du 07 décembre 2022: SMIG 52,000 XOF/month (2026). -/
def smigMonthly : Int := 52000

/-- Décret n° 1968-341 / CNSS Bénin: cap of 6 eligible children per household. -/
def maxChildren : Nat := 6

private def optBool (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def fieldBool? (g : CanonGlobal) (k : String) : Option Bool :=
  match optBool g.raw k with
  | some b => some b
  | none => optBool g.household.raw k

/-- CNSS coverage toggle (`w5Contrib`, consistent with `BjTax/Basic.lean`; defaults to `true`). -/
def w5Enabled (g : CanonGlobal) : Bool :=
  (fieldBool? g "w5Contrib").getD true

/-- Residence in Benin (Loi n° 98-019, Art. 115 (1)). Defaults to resident when unstated. -/
def isResident (g : CanonGlobal) : Bool :=
  let nonRes := (fieldBool? g "nonResident").getD false
  let res := (fieldBool? g "resident").getD true
  !nonRes && res

private def rawAdults (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.toList
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => a.toList
    | _ => []

private def rawChildren (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«children».name with
  | .ok (.arr a) => a.toList
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«children».name with
    | .ok (.arr a) => a.toList
    | _ => []

private def childOptBool (j? : Option Json) (k : String) : Option Bool :=
  match j? with
  | some j => optBool j k
  | none => none

private def childFlag (j? : Option Json) (k : String) : Bool :=
  match j? with
  | some j => boolField j k false
  | none => false

/-- Maximum qualifying months across adults earning ≥ monthly SMIG (52,000 XOF/month × monthsPaid).
    Taking `max` enforces Loi n° 98-019 Art. 40 non-cumulation (most advantageous parent, no stacking)
    and is symmetric under adult/spouse swap. -/
def qualifyingMonths (g : CanonGlobal) : Int :=
  let rec go (as : List Adult) (rs : List Json) (best : Int) : Int :=
    match as with
    | [] => best
    | a :: as' =>
      let (r?, rs') := match rs with
        | r :: rest => (some r, rest)
        | [] => (none, [])
      let rawN := match r? with
        | some r => TaxKernel.K.«monthsPaid».int r 12
        | none => 12
      let n := if rawN < 1 || rawN > 12 then 12 else rawN
      let best' := if a.wages ≥ n * smigMonthly && n > best then n else best
      go as' rs' best'
  go g.household.adults (rawAdults g) 0

/-- Loi n° 98-019 Art. 114 & CNSS Bénin:
    - age 0–5: eligible unconditionally (preschool; periodic medical visit)
    - age 6–17: eligible as school-age minor unless explicitly flagged non-student (`student = false`
      or `inEducation = false`) and not `apprentice` / `disabled`
    - age 18–21: eligible if `student`, `inEducation`, `apprentice`, or `disabled`
    - age > 21: ineligible. -/
def childEligible (age : Nat) (student? inEd? : Option Bool) (apprentice disabled : Bool) : Bool :=
  if age < 6 then true
  else if age < 18 then
    apprentice || disabled || (student? != some false && inEd? != some false)
  else if age ≤ 21 then
    student?.getD false || inEd?.getD false || apprentice || disabled
  else false

/-- Number of eligible dependent children in the household, capped at 6 (Décret n° 1968-341 / CNSS). -/
def eligibleChildCount (g : CanonGlobal) : Nat :=
  let rec go (cs : List Child) (rs : List Json) (acc : Nat) : Nat :=
    match cs with
    | [] => acc
    | c :: cs' =>
      let (r?, rs') := match rs with
        | r :: rest => (some r, rest)
        | [] => (none, [])
      let st? := childOptBool r? "student"
      let ed? := childOptBool r? "inEducation"
      let app := childFlag r? "apprentice"
      let dis := childFlag r? "disabled"
      go cs' rs' (if childEligible c.age st? ed? app dis then acc + 1 else acc)
  min maxChildren (go g.household.children (rawChildren g) 0)

/-- Annual CNSS family allowance amount (XOF), or `none` when no benefit applies. -/
def amount (g : CanonGlobal) : Option Int :=
  if g.companyOnly || !w5Enabled g || !isResident g then none
  else
    let qm := qualifyingMonths g
    if qm ≤ 0 then none
    else
      let n := eligibleChildCount g
      if n == 0 then none else some ((n : Int) * qm * monthlyRate)

def statute : String :=
  "Loi n° 98-019 du 21 mars 2003 (Code de sécurité sociale) arts. 40, 43-46, 114-116; Décret n° 2014-786 du 31 décembre 2014 art. 1er (2 500 FCFA/mois); Décret n° 2022-692 du 07 décembre 2022 (SMIG 52 000 FCFA/mois); Décret n° 1968-341 (plafond 6 enfants); CGI 2026 art. 120-2 (exonération ITS)"

def rule : BenefitRule :=
  { name := "CNSS allocations familiales",
    statute := statute,
    amount := amount }

/-! ## Statutory boundary checks -/

private def mkHH (wages : List Int) (children : List Child) (raw : Json := Json.null) : CanonGlobal :=
  let hh : HouseholdLine := { id := "t", year := 2026, adults := wages.map (fun w => { wages := w }), children := children, raw := raw }
  { id := "t", year := 2026, household := hh, raw := raw }

-- 0 children: rule absent (output byte-for-byte unchanged)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [2400000] []) == none
-- 1 and 3 eligible children (12 months): 30,000 and 90,000 XOF/yr
#guard amount (mkHH [2400000] [{ age := 5 }]) == some 30000
#guard amount (mkHH [2400000] [{ age := 5 }, { age := 8 }, { age := 12 }]) == some 90000
-- 6-child cap (Décret n° 1968-341 / CNSS): 6 children = 180,000; 7 children capped at 6 = 180,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [2400000] (List.replicate 6 { age := 5 })) == some 180000
#guard amount (mkHH [2400000] (List.replicate 7 { age := 5 })) == some 180000
-- SMIG boundary (Décret n° 2022-692): 12 × 52,000 = 624,000 XOF/yr
#guard amount (mkHH [624000] [{ age := 5 }]) == some 30000
#guard amount (mkHH [623999] [{ age := 5 }]) == none
-- Partial-year monthsPaid (e.g. 6 months × 52,000 = 312,000 XOF -> 6 × 2,500 = 15,000 XOF)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [312000] [{ age := 5 }]
  (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", 312000), ("monthsPaid", 6)]])])) == some 15000
#guard amount (mkHH [311999] [{ age := 5 }]
  (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", 311999), ("monthsPaid", 6)]])])) == none
-- Art. 40 non-cumulation & spouse-swap symmetry
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [2400000, 2400000] [{ age := 5 }, { age := 8 }]) == some 60000
#guard amount (mkHH [2400000, 0] [{ age := 5 }]) == amount (mkHH [0, 2400000] [{ age := 5 }])
-- Two sub-SMIG wages do not combine to meet individual SMIG
#guard amount (mkHH [400000, 400000] [{ age := 5 }]) == none
-- Age boundaries (Art. 114): 5 eligible, 17 eligible by default, 18 ineligible without status
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [2400000] [{ age := 17 }]) == some 30000
#guard amount (mkHH [2400000] [{ age := 18 }]) == none
-- Explicit non-student minor (age 10) ineligible; student/apprentice/disabled age 18–21 eligible; age 22 ineligible
#guard amount (mkHH [2400000] [{ age := 10 }, { age := 19 }, { age := 21 }, { age := 22 }]
  (Json.mkObj [("children", Json.arr #[
    Json.mkObj [("age", 10), ("student", false)],
    Json.mkObj [("age", 19), ("student", true)],
    Json.mkObj [("age", 21), ("disabled", true)],
    Json.mkObj [("age", 22), ("student", true)]])])) == some 60000
-- Self-employed or pension-only (wages = 0): ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount { id := "se", year := 2026, household := { id := "se", adults := [{ wages := 0, selfEmployment := 5000000 }], children := [{ age := 5 }] } } == none
#guard amount { id := "p", year := 2026, household := { id := "p", adults := [{ wages := 0, pension := 2000000 }], children := [{ age := 5 }] } } == none
-- Non-resident or w5Contrib = false: ineligible
#guard amount (mkHH [2400000] [{ age := 5 }] (Json.mkObj [("nonResident", true)])) == none
#guard amount (mkHH [2400000] [{ age := 5 }] (Json.mkObj [("resident", false)])) == none
#guard amount (mkHH [2400000] [{ age := 5 }] (Json.mkObj [("w5Contrib", false)])) == none
-- Company-only: ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount { (mkHH [2400000] [{ age := 5 }]) with entity := .company } == none

end BjGlobal.Y2026.FamilyBenefits
