import EeGlobal.Pit

/-!
# EE 2025 & 2026: employer social contributions (2200) and payroll taxes (3000)

Sources:
* Sotsiaalmaksuseadus (SMS), Riigi Teataja consolidated texts `rt_sms_127092024008.xml` (2025-01-01..2025-12-31,
  sha256 `d95a81b2e3c90726406e3df6a1456e9014cd34508de747f3e7cd5a4fc7288b6e`) and `rt_sms_130122025034.xml`
  (2026-01-01..2026-05-21, sha256 `dfcc8884c389597301af4179657c98f95d82cd359d1fbba55214df6e58c8dc23`; § 2, § 2^1, § 7
  unchanged across all 2026 redactions through `rt_sms_121112026038.xml`):
  - § 7 (1): "Sotsiaalmaksu määr on 33 protsenti maksustatavalt summalt."
  - § 2 (2): "Sotsiaalmaksu makstakse töötajale või ametnikule kuu eest makstud tasult, kuid mitte vähem kui käesoleva
    seaduse §-s 2^1 nimetatud kuumääralt."
  - § 2 (4): actual remuneration without the kuumäär floor for p. 3 ("kes kasvatab ... alla kolmeaastast last või kolme
    või enamat alla 19-aastast last") and p. 6 ("kes saab pensioni Eesti riigilt ... riikliku pensioni saaja").
* 2025. aasta riigieelarve seadus (`rt_res2025_123122024014.xml`, sha256
  `35260c522de0fb2e637926d7eec5b9a94c9d271527428827b781fadc35a9c647`) § 2 (7):
  "Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 820 eurot." (12 × 820 =
  9 840 EUR/yr.)
* 2026. aasta riigieelarve seadus (`rt_res2026_118122025022.xml`, sha256
  `b73f45c042b3fbbc148c57d60ad5718c77779a29597458ef843ec8fc71b6b148`) § 2 (6):
  "Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 886 eurot." (12 × 886 =
  10 632 EUR/yr.)
* Töötuskindlustuse seadus (TKindlS, `rt_tkindls_106072023111.xml`, `rt_tkindls_103062025005.xml`) §§ 3 (2) p. 3,
  40 (1) p. 1-2, 41, 42 (1) p. 2 and VV määrus RT I 24.09.2024, 4 (`reg_124092024004.xml`) § 1 (2):
  "Tööandja töötuskindlustusmakse määr aastatel 2025–2028 on 0,8 protsenti".
-/

namespace EeGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Sotsiaalmaks", sched := Schedule.flat 3300, ceiling := -1 }
def c1 : Contribution := { name := "Töötuskindlustusmakse (tööandja)", sched := Schedule.flat 80, ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Sotsiaalmaksuseadus § 7 (1): 33 %"),
   (c1, .sscEmployer, "TKindlS § 41; RT I 24.09.2024, 4 § 1 (2): 0,8 %")]

/-- Annual minimum social-tax base (12 × kuumäär, SMS § 2 (2), § 2^1): 9 840 EUR in 2025, 10 632 EUR in 2026. -/
def kuumaarAnnual (y : Nat) : Int := if y ≥ 2026 then 10632 else 9840

/-- SMS § 2 (2) binds employees/officials (not § 2 (1) p. 4 management-board fees), except § 2 (4) p. 3 (raising a
child under 3 or ≥ 3 children under 19) and § 2 (4) p. 6 (state pension recipient, pension > 0). -/
def noMinObligation (g : CanonGlobal) (a : Adult) : Bool :=
  boolField g.household.raw "boardMember" || 0 < a.pension
    || g.household.children.any (·.age < 3)
    || (g.household.children.filter (·.age < 19)).length ≥ 3

def stStatute (y : Nat) : String :=
  if y ≥ 2026 then
    "Sotsiaalmaksuseadus § 7 (1) (33 %), § 2 (2), (4), § 2^1; 2026. a riigieelarve seadus § 2 (6) (kuumäär 886 EUR)"
  else
    "Sotsiaalmaksuseadus § 7 (1) (33 %), § 2 (2), (4), § 2^1; 2025. a riigieelarve seadus § 2 (7) (kuumäär 820 EUR)"

def uiStatute : String := "TKindlS §§ 40 (1), 41, 42 (1) p. 2; RT I 24.09.2024, 4 § 1 (2): 0,8 %"

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdChargesAt (yMin : Nat) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let y := max yMin g.year
  let bm := boolField g.household.raw "boardMember"
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let baseFn := fun w => if noMinObligation g a then w else max (kuumaarAnnual y) w
    [charge .sscEmployer c0.name a.wages baseFn (fun b => c0.amount b) (event := s!"adult {i + 1}") (level := .social)
      (bearer := .employer) (statute := stStatute y)]
    ++ (if bm then [] else
        [charge .sscEmployer c1.name a.wages id (fun x => c1.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := uiStatute)])

def householdCharges (g : CanonGlobal) : List Charge := householdChargesAt 2025 g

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

set_option linter.unusedVariables false in
def families2026 : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdChargesAt 2026 g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["EE 2200/3000: Sotsiaalmaksuseadus §§ 2, 2^1, 7 and TKindlS §§ 40-42 (2025 & 2026)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["social tax minimum obligation (SMS § 2 (2)-(4)): annual 12 x kuumäär applied except boardMember, pension > 0 (§ 2 (4) p. 6) or child < 3 / >= 3 children < 19 (§ 2 (4) p. 3); part-year employment (§ 2 (3)), reduced work ability, students and shortened hours not in input"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

#guard c0.amount 50000 == 16500
#guard c0.amount 200000 == 66000
#guard c1.amount 50000 == 400
#guard c1.amount 200000 == 1600
#guard c0.amount (max (kuumaarAnnual 2025) 443) + c1.amount 443 == 3250
#guard c0.amount (max (kuumaarAnnual 2026) 443) + c1.amount 443 == 3511

end EeGlobal.Social
