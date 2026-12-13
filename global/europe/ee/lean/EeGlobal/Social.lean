import EeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# EE 2025 & 2026: employer social contributions (2200) and payroll taxes (3000)

Sources:
* Sotsiaalmaksuseadus (SMS), Riigi Teataja consolidated texts `rt_sms_127092024008.xml` (2025-01-01..2025-12-31,
  sha256 `d95a81b2e3c90726406e3df6a1456e9014cd34508de747f3e7cd5a4fc7288b6e`) and `rt_sms_130122025034.xml`
  (2026-01-01..2026-05-21, sha256 `dfcc8884c389597301af4179657c98f95d82cd359d1fbba55214df6e58c8dc23`; §§ 2, 2^1, 7, 8, 9
  unchanged across all 2026 redactions through `rt_sms_121112026038.xml`):
  - § 7 (1): "Sotsiaalmaksu määr on 33 protsenti maksustatavalt summalt."
  - § 8 (1): "Sotsiaalmaksuga maksustamise periood on kalendrikuu."
  - § 2 (2): "Sotsiaalmaksu makstakse töötajale või ametnikule kuu eest makstud tasult, kuid mitte vähem kui käesoleva
    seaduse §-s 2^1 nimetatud kuumääralt."
  - § 2 (3) p. 3: "... kuid mitte vähem kui käesoleva seaduse §-s 2^1 nimetatud kuumääralt proportsionaalselt sellel kuul
    töötatud ajaga ... 3) töötaja või ametniku puhul, kes on asunud tööle või lahkunud töölt sellel kuul."
  - § 2 (4): actual remuneration without the kuumäär floor for p. 3 ("kes kasvatab ... alla kolmeaastast last või kolme
    või enamat alla 19-aastast last") and p. 6 ("kes saab pensioni Eesti riigilt ... riikliku pensioni saaja").
* 2025. aasta riigieelarve seadus (`rt_res2025_123122024014.xml`, sha256
  `35260c522de0fb2e637926d7eec5b9a94c9d271527428827b781fadc35a9c647`) § 2 (7):
  "Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 820 eurot."
* 2026. aasta riigieelarve seadus (`rt_res2026_118122025022.xml`, sha256
  `b73f45c042b3fbbc148c57d60ad5718c77779a29597458ef843ec8fc71b6b148`) § 2 (6):
  "Sotsiaalmaksuseaduse § 2^1 alusel kehtestatav sotsiaalmaksu maksmise aluseks olev kuumäär on 886 eurot."
* Töötuskindlustuse seadus (TKindlS, `rt_tkindls_106072023111.xml`, `rt_tkindls_103062025005.xml`) §§ 3 (2) p. 3,
  40 (1) p. 1-2, 41, 42 (1) p. 2, 42 (3) ("ümardatakse sendi täpsusega") and VV määrus RT I 24.09.2024, 4
  (`reg_124092024004.xml`) § 1 (2): "Tööandja töötuskindlustusmakse määr aastatel 2025–2028 on 0,8 protsenti".
* Rounding to integer EUR output: Maksukorralduse seadus (MKS, `europe/ee/law/mks_wb20250804.txt`) § 97 ("Tasumisele kuuluv
  maksusumma ... ümardatakse sendi täpsusega") and TKindlS § 42 (3) compute tax to the cent; conversion to whole-euro `Int`
  uses half-up rounding (`Rule.mode := .halfUp`, matching `EeTax.euros c = divR .halfUp c 100`) on both 2025 and 2026 keys
  (e.g. 2025 floor 9 840 × 33 % = 3 247,20 -> 3 247 EUR; 2026 floor 10 632 × 33 % = 3 508,56 -> 3 509 EUR).
-/

namespace EeGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Sotsiaalmaks", sched := Schedule.flat 3300, ceiling := -1, round := { mode := .halfUp } }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Töötuskindlustusmakse (tööandja)", sched := Schedule.flat 80, ceiling := -1, round := { mode := .halfUp } }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Sotsiaalmaksuseadus § 7 (1): 33 %; MKS § 97 (.halfUp to whole EUR)"),
   (c1, .sscEmployer, "TKindlS §§ 41, 42 (3); RT I 24.09.2024, 4 § 1 (2): 0,8 % (.halfUp to whole EUR)")]

/-- Monthly social-tax kuumäär (SMS § 2^1): 820 EUR in 2025, 886 EUR in 2026. -/
def kuumaarMonthly (y : Nat) : Int := if y ≥ 2026 then 886 else 820

/-- Annual minimum social-tax base for 12 full months: 9 840 EUR in 2025, 10 632 EUR in 2026. -/
def kuumaarAnnual (y : Nat) : Int := 12 * kuumaarMonthly y

/-- Extract adult `i`'s JSON object from `g.household.raw` if present. -/
def adultJsonAt (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr arr) => if h : i < arr.size then arr[i] else Lean.Json.null
  | _ => Lean.Json.null

/-- SMS § 2 (3) p. 3: months worked in the year (`1..12`) from `adults[i].monthsWorked` (else `household.monthsWorked`);
absent or ≤ 0 defaults to 12 full months. -/
def monthsWorkedOf (g : CanonGlobal) (i : Nat) : Int :=
  let mAdult := TaxKernel.K.«monthsWorked».int (adultJsonAt g i) 0
  let mHh := TaxKernel.K.«monthsWorked».int g.household.raw 0
  let m := if 0 < mAdult then mAdult else mHh
  if 1 ≤ m && m ≤ 12 then m else 12

/-- Optional `monthlyWages` array on `household` (`EeTax.monthlyList`, adult 0): per-month floor `max kuumäär mw` on
active months (`mw > 0`) under SMS § 8 (1) and § 2 (2)-(3). -/
def monthlyWagesFloorBase (g : CanonGlobal) (y : Nat) (i : Nat) : Option Int :=
  if i != 0 then none else
  match EeTax.monthlyList g.household with
  | some ms =>
    let active := ms.filter (· > 0)
    if active.isEmpty then none else
    let km := kuumaarMonthly y
    some (active.foldl (fun acc mw => acc + max km mw) 0)
  | none => none

/-- SMS § 2 (2) and (4) pp. 3, 6: a pension amount alone does not remove the minimum.
Per-adult p. 6 inputs attest to actual status in all modelled wage months: pension from the Estonian state,
a social-security treaty or EU coordination, or partial/absent work ability determined under the Work Ability Allowance Act. -/
def noMinObligation (g : CanonGlobal) (adultIdx : Nat) : Bool :=
  let facts := adultJsonAt g adultIdx
  TaxKernel.K.«boardMember».bool g.household.raw
    || TaxKernel.K.«employerSmsStatePensionRecipient».bool facts
    || TaxKernel.K.«employerSmsReducedWorkAbility».bool facts
    || g.household.children.any (·.age < 3)
    || (g.household.children.filter (·.age < 19)).length ≥ 3

def stStatute (y : Nat) : String :=
  if y ≥ 2026 then
    "Sotsiaalmaksuseadus § 7 (1) (33 %), § 2 (2)-(4), § 2^1, § 8 (1); 2026. a riigieelarve seadus § 2 (6) (kuumäär 886 EUR); MKS § 97 (.halfUp)"
  else
    "Sotsiaalmaksuseadus § 7 (1) (33 %), § 2 (2)-(4), § 2^1, § 8 (1); 2025. a riigieelarve seadus § 2 (7) (kuumäär 820 EUR); MKS § 97 (.halfUp)"

def uiStatute : String := "TKindlS §§ 40 (1), 41, 42 (1) p. 2, 42 (3) (.halfUp); RT I 24.09.2024, 4 § 1 (2): 0,8 %"

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdChargesAt (yMin : Nat) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let y := max yMin g.year
  let bm := TaxKernel.K.«boardMember».bool g.household.raw
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let baseFn := fun w =>
      if noMinObligation g i then w else
      match monthlyWagesFloorBase g y i with
      | some mb => max mb w
      | none => max (monthsWorkedOf g i * kuumaarMonthly y) w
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

def notes : List String := ["EE 2200/3000: Sotsiaalmaksuseadus §§ 2, 2^1, 7, 8 and TKindlS §§ 40-42; MKS § 97 (.halfUp) (2025 & 2026)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["social tax minimum obligation (SMS § 2 (2)-(4)): m × kuumäär applied (monthsWorked 1..12 or monthlyWages, default 12; existing boardMember and child exceptions); p. 6 status from adult employerSmsStatePensionRecipient or employerSmsReducedWorkAbility across wage months; changes of status, mid-month day proration (§ 2 (3)), students and shortened hours not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 16500
#guard c0.amount 200000 == 66000
#guard c1.amount 50000 == 400
#guard c1.amount 200000 == 1600
-- Half-up rounding (MKS § 97, TKindlS § 42 (3), EeTax.euros): 2025 floor 9 840 × 33 % = 3 247,20 -> 3 247; 2026 floor 10 632 × 33 % = 3 508,56 -> 3 509; UI on 443 = 3,54 -> 4
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount (kuumaarAnnual 2025) == 3247
#guard c0.amount (kuumaarAnnual 2026) == 3509
#guard c0.amount (max (kuumaarAnnual 2025) 443) + c1.amount 443 == 3251
#guard c0.amount (max (kuumaarAnnual 2026) 443) + c1.amount 443 == 3513
-- SMS § 2 (3) proportional months: 6 months -> 6 × 820 = 4 920 (1 623,60 -> 1 624 EUR) in 2025; 6 × 886 = 5 316 (1 754,28 -> 1 754 EUR) in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount (6 * kuumaarMonthly 2025) == 1624
#guard c0.amount (6 * kuumaarMonthly 2026) == 1754

end EeGlobal.Social

-- B2 statute tests: begin (expected values hand-computed from the provisions quoted in this module's docstring; not the model's output)
-- provenance: statute (SMS § 7 (1) "33 protsenti"; § 2 (2) "mitte vähem kui ... kuumääralt"; 2025. a riigieelarve seadus § 2 (7) "kuumäär on 820 eurot"; VV määrus RT I 24.09.2024, 4 § 1 (2) "0,8 protsenti"; MKS § 97 to the cent, whole euros half-up, quoted): annual floor 12 x 820 = 9 840 eurot; wages 9 839 / 9 841
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 9839 }], children := [] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [3247, 79]
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 9841 }], children := [] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [3248, 79]
-- provenance: statute (SMS § 2 (4) p. 3: no floor for a person "kes kasvatab ... alla kolmeaastast last või kolme või enamat alla 19-aastast last", quoted): wages 5 000 eurot; children (2) / (3) / (18, 18, 18) / (19, 18, 18)
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 5000 }], children := [{ age := 2 }] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [1650, 40]
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 5000 }], children := [{ age := 3 }] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [3247, 40]
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 5000 }], children := [{ age := 18 }, { age := 18 }, { age := 18 }] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [1650, 40]
#guard ((EeGlobal.Social.householdChargesAt 2025 ({ id := "h", year := 2025, household := { id := "h", year := 2025, adults := [{ wages := 5000 }], children := [{ age := 19 }, { age := 18 }, { age := 18 }] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [3247, 40]
-- provenance: statute (2026. a riigieelarve seadus § 2 (6) "kuumäär on 886 eurot"; SMS § 7 (1) 33 %, quoted): annual floor 12 x 886 = 10 632 eurot; wages 10 631 -> 3 508,56 -> 3 509; UI 85,05 -> 85
#guard ((EeGlobal.Social.householdChargesAt 2026 ({ id := "h", year := 2026, household := { id := "h", year := 2026, adults := [{ wages := 10631 }], children := [] } } : TaxKernel.Global.CanonGlobal)).map (·.due)) == [3509, 85]
-- B2 statute tests: end
