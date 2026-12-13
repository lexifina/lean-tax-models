import PlGlobal.Social
import TaxKernel.WellFormed

/-!
# Poland 2026: employer social contributions (2200)

Sources: ustawa o systemie ubezpieczeń społecznych, t.j. **Dz.U. 2026 poz. 199** (obwieszczenie of 9.2.2026): art. 22
ust. 1 pkt 1 "19,52 % podstawy wymiaru", pkt 2 "8,00 %", art. 16 ust. 1 ("w równych częściach") and ust. 1b ("6,5 %
podstawy wymiaru płatnicy składek"): unchanged; **M.P. 2025 poz. 1206**: "kwota ograniczenia rocznej podstawy wymiaru
składek na ubezpieczenia emerytalne i rentowe w roku 2026 wynosi 282 600 zł".
-/

namespace PlGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { PlGlobal.Social.c0 with ceiling := 282600 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { PlGlobal.Social.c1 with ceiling := 282600 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "ustawa o systemie ubezpieczeń społecznych art. 22 ust. 1 pkt 1 (19,52 %), art. 16 ust. 1, art. 19 ust. 1; t.j. Dz.U. 2026 poz. 199; M.P. 2025 poz. 1206: 282 600 zł"),
   (c1, .sscEmployer, "ustawa o systemie ubezpieczeń społecznych art. 22 ust. 1 pkt 2 (8,00 %), art. 16 ust. 1b (6,5 % płatnicy), art. 19 ust. 1; t.j. Dz.U. 2026 poz. 199; M.P. 2025 poz. 1206")]

/-- As the 2025 family (`PlGlobal.Social`), with the 2026 ceiling. -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/-- Dz.U. 2026 poz. 62 art. 25: Fundusz Pracy 1,0 % (basis points). -/
def fpRate26 : Int := 100
/-- Dz.U. 2026 poz. 62 art. 26: Fundusz Solidarnościowy 1,45 % (basis points). -/
def fsRate26 : Int := 145
/-- Dz.U. 2026 poz. 62 art. 27: FGŚP 0,10 % (basis points). -/
def fgspRate26 : Int := 10
/-- Dz.U. 2025 poz. 1242 § 1: minimum wage from 1.1.2026, 4806 zł per month. -/
def minWage26 : Int := 4806

def employmentFunds26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let female := (g.raw.getObjValAs? Bool "plFundsFemale").toOption.getD false
  let temporary := (g.raw.getObjValAs? Bool "plFundsTemporaryExemption").toOption.getD false
  let disabled := (g.raw.getObjValAs? Bool "plFpDisabledEmployerExemption").toOption.getD false
  let covered := (g.raw.getObjValAs? Bool "plFgspCoveredEmployer").toOption.getD true
  let aggregateMinimum := (g.raw.getObjValAs? Bool "plFpAggregateMinimumMet").toOption.getD false
  let ageLimit : Nat := if female then 55 else 60
  let make := fun (w : Int) (age : Nat) (n : Int) (event : String) (tradeMinimum : Bool) =>
    if w <= 0 || age >= ageLimit || temporary then [] else
    let basis := pos w
    let fp := if !disabled && (aggregateMinimum || tradeMinimum || basis >= 12 * minWage26) then
      [charge .sscEmployer "Fundusz Pracy" (n * basis) id
        (fun _ => n * divR .down (fpRate26 * basis) BP) (event := event) (level := .social) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "Dz.U.2026poz62 art25/39: FP1% from1Jan2026; Dz.U.2025poz1242 s1/3: monthlyminimum4806; base/age/reliefs carried forward,2026unverified"),
       charge .payroll "Fundusz Solidarnościowy" (n * basis) id
        (fun _ => n * divR .down (fsRate26 * basis) BP) (event := event) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "FSAct1/4, Dz.U.2024poz1848; Budget2026art26/39:1.45% from1Jan2026; FP base and exemptions carried forward,2026unverified")]
      else []
    let fgsp := if covered then
      [charge .sscEmployer "Fundusz Gwarantowanych Świadczeń Pracowniczych" (n * basis) id
        (fun _ => n * divR .down (fgspRate26 * basis) BP) (event := event) (level := .social) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "ClaimsProtectionAct9-10,29, Dz.U.2025poz433; Budget2026art27/39:0.10% from1Jan2026; uncapped/no minimum/age/exemptions carried forward,2026unverified")]
      else []
    fp ++ fgsp
  if g.entity == .company then
    let n : Int := max 1 (g.company.employees : Int)
    let age := (g.raw.getObjValAs? Nat "plFundsEmployeeAge").toOption.getD 40
    make (pos g.company.payroll / n) age n "payroll" false
  else
    g.household.adults.zipIdx.flatMap fun (a, i) =>
      -- Labour Market Act art. 259 ust. 2; FS Act art. 4 applies the same base condition.
      make a.wages a.age 1 s!"adult {i + 1}" (PlGlobal.Social.ordinaryTradeMeetsFundsMinimum g i a)

/-- The currentbaseline adds accident insurance and three employment funds.
Retain their represented2025 rules while the2026 budget/risk rules are unread.
FP/FS/FGSP rates and the4806 minimum are read for2026; other eligibility remains carried forward,2026unverified.
Current2026 pension/disability ceilings above remain independently selected. -/
def carriedExtraCharges (g : CanonGlobal) : List Charge :=
  let oldInput := { g with year := 2025 }
  ((PlGlobal.Social.accidentCharges2025 oldInput).map fun ch =>
    { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" }) ++ employmentFunds26 g

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .payroll],
     run := fun args g prev => householdCharges g ++ companyCharges g ++ carriedExtraCharges g }]

-- the year boundary: a wage of 300 000 zł pays on 282 600 in 2026 (27 581,76), on 260 190 in 2025 (25 394,54); whole
-- złoty rounded down as the kernel `Contribution` does
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 300000 == 27581
#guard PlGlobal.Social.c0.amount 300000 == 25394
#guard c1.amount 300000 == 18369
#guard c0.amount 50000 == 4880

end PlGlobal.Y2026.Social

-- B8 statute tests: begin
/- B8 (wrong-number detection): SUS art. 19 ust. 1 with M.P. 2025 poz. 1206 ("kwota ograniczenia rocznej podstawy wymiaru
składek ... w roku 2026 wynosi 282 600 zł"): the employer's emerytalne 9,76 % and rentowe 6,5 % on wages of 300 000 zł
stop at 282 600: 27 581,76 -> 27 581 and 18 369 (kernel: down to the złoty); below the ceiling 100 000 -> 9 760. -/
-- provenance: statute (SUS arts. 16, 19 ust. 1, 22 ust. 1 (t.j. Dz.U. 2026 poz. 199, law/sus_tj2026_1474.txt); M.P. 2025 poz. 1206, law/pl_mp2025_1206_b8_20261212.txt, via anchor anchor_PlTax_eeEmerytalne)
#guard PlGlobal.Y2026.Social.c0.amount 300000 == 27581 && PlGlobal.Y2026.Social.c1.amount 300000 == 18369
#guard PlGlobal.Y2026.Social.c0.amount 282600 == 27581 && PlGlobal.Y2026.Social.c0.amount 100000 == 9760
-- B8 statute tests: end
