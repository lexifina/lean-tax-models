import HuGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# HU 2025: employer social contributions (2200) and payroll taxes (3000)

Source: 2018. évi LII. törvény a szociális hozzájárulási adóról, net.jogtar.hu (Wolters Kluwer, private publisher of the consolidated text; the same route as the VAT act), `hu/law/szocho.html`.
* 2. § (1): "Az adó mértéke az adóalap 13 százaléka, az 1. § (4) bekezdésben foglalt esetekben a juttatások adóalapként meghatározott összegének 13 százaléka."
-/

namespace HuGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Szociális hozzájárulási adó", sched := Schedule.flat 1300, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "2018. évi LII. törvény 2. § (1): az adóalap 13 százaléka")]

/-- Szocho tv. § 5 (1) g), Tbj. § 4 points 11,17 and Tny. § 18 (1) g): asserted supplemental status excludes the payer contribution. -/
private def supplementalAdult (g : CanonGlobal) (i : Nat) : Bool :=
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs =>
      let a := xs.getD i Lean.Json.null
      TaxKernel.K.«huPensioner».bool a (TaxKernel.K.«retired».bool a && TaxKernel.K.«age».int a 0 ≥ 65 && TaxKernel.K.«pension».int a 0 > 0)
  | _ => false

/-- Szocho tv. §§ 3 (9) a), 5 (1a) a), (1b), 34 point 16: an asserted 2026 qualifying
mother's own-right pensioner wages have a same-payer excess charge only when the
allowance is claimed, the payer would withhold an advance, all included income is
stated, and no connected payer has to be aggregated. The 2026 indexed fourfold
annual-average threshold is HUF 34,356,720 (HE 2025/52; NAV 100, 2026 § 6.3). -/
private def motherPayerBase (g : CanonGlobal) (i : Nat) (wages : Int) : Option Int :=
  if g.household.year != 2026 then none else
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs =>
      let a := xs.getD i Lean.Json.null
      let base := TaxKernel.K.«huMotherPayerBase».int a (-1)
      -- Tbj. § 4 points 11,17; Szocho tv. § 5 (1a): require asserted own-right pensioner status.
      -- Szocho tv. § 34 point 16: "anyák kedvezménye" is the Szja tv. 29/D. § allowance, the 2025. évi XV. törvény
      -- allowance (mothers of three) and the 2025. évi XIV. törvény allowance (mothers of two; no input yet).
      if TaxKernel.K.«huPensioner».bool a false && (TaxKernel.K.«huMother4».bool a || TaxKernel.K.«huMother3».bool a) &&
         TaxKernel.K.«huMotherAllowanceClaimed».bool a && TaxKernel.K.«huMotherPayerWithholds».bool a &&
         TaxKernel.K.«huMotherNoConnectedPayer».bool a &&
         TaxKernel.K.«huMotherPayerOnlyWages».bool a && 0 ≤ base && base ≤ wages then
        some base
      else none
  | _ => none

/-- On household wages: ordinary payer charge, or the explicit 2026 pensioner-mother excess. -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx).flatMap fun (a, i) =>
    if a.wages ≤ 0 then []
    else if supplementalAdult g i then
      match motherPayerBase g i a.wages with
      | some base =>
          [charge .sscEmployer c0.name base id (fun x => c0.amount (max 0 (x - 34356720)))
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "2018. évi LII. törvény 3. § (9) a), 5. § (1a) a), (1b), 2. § (1): 2026 same-payer qualifying-mother excess")]
      | none => []
    else
      contribs.map fun (c, o, st) =>
        charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["HU 2200/3000: Szocho tv. 2025 and 2026 NJT dated texts; 2026 § 5 (1a) a) pensioner-mother payer exception uses the published annual-average threshold"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["the employer's allowances (szocho kedvezmények) not modelled"] else [])
  ++ (if g.household.year == 2026 &&
         (g.household.adults.zipIdx).any (fun (a, i) =>
           0 < a.wages && supplementalAdult g i && (motherPayerBase g i a.wages).isNone) then
        ["2026 own-right pensioner mother payer charge needs an asserted qualifying-mother allowance claim (huMother4 or huMother3), qualifying same-payer wage base, withholding duty and absence of connected payers or other included income"]
      else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 6500
#guard c0.amount 200000 == 26000

end HuGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/szocho.txt: "ik a társadalombiztosítási járulék alapjával (ide nem értve a felszolgálási díjat). 2. Az adó mértéke és fizetendő összege 2. § (1) * Az adó mértéke az adóalap 13 százaléka, az 1. § (4) bekezdésben fo", quoted; szocho 13 %): earnings 10,000 and 50,000, below any ceiling, bear 1,300 and 6,500
#guard HuGlobal.Social.c0.amount 10000 == 1300
#guard HuGlobal.Social.c0.amount 50000 == 6500
-- B3 social statute tests: end
