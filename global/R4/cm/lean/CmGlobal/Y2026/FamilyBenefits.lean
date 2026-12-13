import TaxKernel.Global2.Benefits
import TaxKernel.Keys

/-!
# Cameroon 2026: CNPS family allowances (`allocations familiales`)

Official statutory basis (tax year 2026):
* **Loi n° 67-LF-7 du 12 juin 1967 instituant un Code des Prestations Familiales**
  (CNPS official compilation *Recueil des textes de base*, 2022, pp. 56–61; CNPS 2026
  `prestations-servies` and `prestations-familiales`):
  - Art. 1er, Art. 3 (1)–(3): salaried workers covered by Art. 1er of the Labour Code
    working in Cameroon and earning at least the monthly SMIG (the administrative
    18 days / 120 hours per month threshold is assumed satisfied when annual wages
    reach 12 × monthly SMIG; voluntary CNPS insurance covers pensions only).
  - Art. 4 & Art. 10: beneficiary and dependent children reside in Cameroon
    (default resident unless `nonResident = true` or `resident = false`).
  - Art. 5 (1) & Art. 11: non-cumulation — only one allowance per eligible dependent
    child per household, even when both spouses are eligible salaried workers.
  - Art. 20 (1)–(2): eligible dependent children are those under age 14 (`age < 14`),
    extended to under age 18 (`age < 18`) if placed in apprenticeship (`apprentice = true`),
    and under age 21 (`age < 21`) if pursuing studies (`student = true` or
    `inEducation = true`) or unable to engage in salaried work due to infirmity or
    incurable illness (`disabled = true`). No cap on the number of eligible children.
  - Art. 21: calculated monthly (`12 × monthlyRate` for a full year).
  - Art. 23: school attendance and medical certificates (administrative compliance;
    not separately modelled).
* **Décret n° 2024/056 du 21 février 2024** (CNPS `textes-reglementaires`, 2026), Art. 1er:
  sets the monthly family allowance at **4,500 XAF per dependent child per month**
  (**54,000 XAF/year**); Art. 2 repeals Décret n° 2016/034.
* **Décret n° 2023/00338/PM du 21 mars 2023**, Art. 1er: sets the monthly SMIG at
  **60,000 XAF/month** (**720,000 XAF/year**) for general sectors (default) and
  **45,000 XAF/month** (**540,000 XAF/year**) for agricultural and related sectors
  (`smigSector`/`sector` = `"agriculture"` / `"agricultural"` / `"agricole"`).
* **Décret n° 2024/0168/PM du 23 février 2024**, Art. 1er: sets the monthly SMIG at
  **43,969 XAF/month** (**527,628 XAF/year**) for State agents governed by the Labour Code
  (`smigSector`/`sector` = `"state"` / `"public"` / `"etat"` / `"état"`).
* **CGI 2026, Art. 31 (2)**: family allowances are exempt from IRPP.
-/

namespace CmGlobal.Y2026.FamilyBenefits
open Lean TaxKernel TaxKernel.Global

/-- Décret n° 2024/056 du 21 février 2024, Art. 1er: 4,500 XAF per child per month. -/
def monthlyRate : Int := 4500

/-- Loi n° 67-LF-7 du 12 juin 1967, Art. 21: 12 monthly payments per full year (54,000 XAF). -/
def annualRate : Int := 12 * monthlyRate

/-- Décret n° 2023/00338/PM du 21 mars 2023, Art. 1er: general-sector SMIG (60,000 XAF/month). -/
def smigMonthlyGeneral : Int := 60000

/-- Décret n° 2023/00338/PM du 21 mars 2023, Art. 1er: agricultural-sector SMIG (45,000 XAF/month). -/
def smigMonthlyAgriculture : Int := 45000

/-- Décret n° 2024/0168/PM du 23 février 2024, Art. 1er: State Labour Code agents SMIG (43,969 XAF/month). -/
def smigMonthlyState : Int := 43969

private def optBool (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def optStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def fieldBool? (g : CanonGlobal) (k : String) : Option Bool :=
  match optBool g.raw k with
  | some b => some b
  | none => optBool g.household.raw k

private def fieldStr? (g : CanonGlobal) (k : String) : Option String :=
  match optStr g.raw k with
  | some s => some s
  | none => optStr g.household.raw k

/-- Residence in Cameroon (Loi n° 67-LF-7, Arts. 4 & 10). Defaults to resident when unstated. -/
def isResident (g : CanonGlobal) : Bool :=
  let nonRes := (fieldBool? g "nonResident").getD false
  let res := (fieldBool? g "resident").getD true
  !nonRes && res

/-- Applicable annual SMIG threshold (12 × monthly SMIG). -/
def smigAnnual (g : CanonGlobal) : Int :=
  let sec := (match fieldStr? g "smigSector" with
    | some s => some s
    | none => fieldStr? g "sector").getD ""
  let s := sec.toLower
  let monthly :=
    if s == "agriculture" || s == "agricultural" || s == "agricole" then smigMonthlyAgriculture
    else if s == "state" || s == "public" || s == "etat" || s == "état" then smigMonthlyState
    else smigMonthlyGeneral
  12 * monthly

/-- At least one adult in the household is a salaried worker earning ≥ annual SMIG
    (Loi n° 67-LF-7, Arts. 1, 3, 5 (1) & 11). -/
def hasEligibleWorker (g : CanonGlobal) : Bool :=
  let threshold := smigAnnual g
  g.household.adults.any fun a => a.wages ≥ threshold

/-- Loi n° 67-LF-7, Art. 20 (1)–(2): under 14; under 18 if apprentice; under 21 if student or disabled. -/
def childEligible (age : Nat) (student apprentice disabled : Bool) : Bool :=
  age < 14 || (apprentice && age < 18) || ((student || disabled) && age < 21)

private def rawChildren (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«children».name with
  | .ok (.arr a) => a.toList
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«children».name with
    | .ok (.arr a) => a.toList
    | _ => []

private def childFlag (j? : Option Json) (k : String) : Bool :=
  match j? with
  | some j => boolField j k false
  | none => false

/-- Number of eligible dependent children in the household (no cap; non-cumulation per household). -/
def eligibleChildCount (g : CanonGlobal) : Nat :=
  let rec go (cs : List Child) (rs : List Json) (acc : Nat) : Nat :=
    match cs with
    | [] => acc
    | c :: cs' =>
      let (r?, rs') := match rs with
        | r :: rest => (some r, rest)
        | [] => (none, [])
      let student := childFlag r? "student" || childFlag r? "inEducation"
      let apprentice := childFlag r? "apprentice"
      let disabled := childFlag r? "disabled"
      go cs' rs' (if childEligible c.age student apprentice disabled then acc + 1 else acc)
  go g.household.children (rawChildren g) 0

/-- Annual CNPS family allowance amount (XAF), or `none` when no benefit applies. -/
def amount (g : CanonGlobal) : Option Int :=
  if g.companyOnly || !isResident g || !hasEligibleWorker g then none
  else
    let n := eligibleChildCount g
    if n == 0 then none else some ((n : Int) * annualRate)

def statute : String :=
  "Loi n° 67-LF-7 du 12 juin 1967 arts. 1, 3, 4, 5, 10, 11, 20, 21; Décret n° 2024/056 du 21 février 2024 art. 1 (4 500 XAF/mois); Décret n° 2023/00338/PM art. 1 & Décret n° 2024/0168/PM art. 1 (SMIG); CGI 2026 art. 31 (2)"

def rule : BenefitRule :=
  { name := "CNPS allocations familiales",
    statute := statute,
    amount := amount }

/-! ## Statutory boundary checks -/

private def mkHH (wages : List Int) (children : List Child) (raw : Json := Json.null) : CanonGlobal :=
  let hh : HouseholdLine := { id := "t", year := 2026, adults := wages.map (fun w => { wages := w }), children := children, raw := raw }
  { id := "t", year := 2026, household := hh, raw := raw }

-- 0 children: rule absent (no change to output)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [3600000] []) == none
-- 1 and 3 eligible children (< 14): 54,000 and 162,000 XAF/yr
#guard amount (mkHH [3600000] [{ age := 5 }]) == some 54000
#guard amount (mkHH [3600000] [{ age := 4 }, { age := 8 }, { age := 12 }]) == some 162000
-- Age boundaries (Art. 20): 13 eligible, 14 ineligible without status
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [3600000] [{ age := 13 }]) == some 54000
#guard amount (mkHH [3600000] [{ age := 14 }]) == none
-- Apprentice (< 18): 17 eligible, 18 ineligible
#guard childEligible 17 false true false == true
#guard childEligible 18 false true false == false
-- Student / disabled (< 21): 20 eligible, 21 ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard childEligible 20 true false false == true
#guard childEligible 21 true false false == false
#guard childEligible 20 false false true == true
#guard childEligible 21 false false true == false
-- JSON child flags round-trip
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [3600000] [{ age := 16 }, { age := 19 }, { age := 18 }]
  (Json.mkObj [("children", Json.arr #[
    Json.mkObj [("age", 16), ("apprentice", true)],
    Json.mkObj [("age", 19), ("student", true)],
    Json.mkObj [("age", 18), ("apprentice", true)]])])) == some 108000
-- SMIG general boundary: 719,999 ineligible, 720,000 eligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [719999] [{ age := 6 }]) == none
#guard amount (mkHH [720000] [{ age := 6 }]) == some 54000
-- SMIG agricultural (540,000) & state Labour Code (527,628)
#guard amount (mkHH [540000] [{ age := 6 }] (Json.mkObj [("smigSector", "agriculture")])) == some 54000
#guard amount (mkHH [539999] [{ age := 6 }] (Json.mkObj [("smigSector", "agriculture")])) == none
#guard amount (mkHH [527628] [{ age := 6 }] (Json.mkObj [("smigSector", "state")])) == some 54000
#guard amount (mkHH [527627] [{ age := 6 }] (Json.mkObj [("smigSector", "state")])) == none
-- Non-cumulation & spouse-swap symmetry (Arts. 5 (1) & 11)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount (mkHH [3600000, 3600000] [{ age := 4 }, { age := 8 }]) == some 108000
#guard amount (mkHH [3600000, 0] [{ age := 4 }]) == amount (mkHH [0, 3600000] [{ age := 4 }])
-- Two sub-SMIG wages do not combine to meet individual SMIG
#guard amount (mkHH [400000, 400000] [{ age := 4 }]) == none
-- Self-employed or pension-only (wages = 0): ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount { id := "se", year := 2026, household := { id := "se", adults := [{ wages := 0, selfEmployment := 5000000 }], children := [{ age := 5 }] } } == none
#guard amount { id := "p", year := 2026, household := { id := "p", adults := [{ wages := 0, pension := 2000000 }], children := [{ age := 5 }] } } == none
-- Non-resident: ineligible (Arts. 4 & 10)
#guard amount (mkHH [3600000] [{ age := 5 }] (Json.mkObj [("nonResident", true)])) == none
#guard amount (mkHH [3600000] [{ age := 5 }] (Json.mkObj [("resident", false)])) == none
-- Company-only: ineligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amount { (mkHH [3600000] [{ age := 5 }]) with entity := .company } == none

end CmGlobal.Y2026.FamilyBenefits
