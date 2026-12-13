import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National Kazakhstan own-account social payments, 2025 and 2026.
Held official versions, hashes, Russian quotes and condition map: owners/KZ/FIXES.md,
2026-11-28 pre-edit review of Social Code arts.243-245 and OSMS Law arts.14,26,28.
Positive selfEmployment keeps the ordinary active IP/equal-month income convention.
Declared contribution income is read from the per-adult numeric fact
`kzOwnMonthlyContributionIncome`; it is never inferred from accounting profit.
Absent or invalid declared income and other regimes remain unsupported.
-/
namespace KzTax.OwnSocial
open TaxKernel TaxKernel.Global Lean

/-- Both budgets: “минимальный размер заработной платы – 85 000 тенге”;
2025 Law141-VIII art.9(1), 2026 Law239-VIII art.7(1). -/
def mzp : Int := 85000

def adultRaw (c : HouseholdLine) (i : Nat) : Json := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null

/-- Social Code art.207(1), 2025/2026: “мужчинам ... 63 лет”,
“с 1 января 2023 года ... 61 года” for women. Missing sex at 61-62 is unsupported. -/
def retirementAge? (a : Adult) (j : Json) : Option Bool :=
  if a.age >= 63 then some true else
  if a.age < 61 then some false else
  match TaxKernel.K.«sex».str j "" with
  | "female" => some true
  | "male" => some false
  | _ => none

def employeeNotes (c : HouseholdLine) : List String :=
  c.adults.zipIdx.flatMap fun (a, i) =>
    if a.wages > 0 && (retirementAge? a (adultRaw c i)).isNone then
      [s!"adult {i + 1}: age 61-62 requires sex female/male for Social Code art.207(1); employee OPV, employer pension/Fund and dependent PIT/payroll tax unsupported"]
    else []

def months (j : Json) : Int := TaxKernel.K.«kzOwnActiveMonths».int j 12

def ordinary (a : Adult) (j : Json) : Bool :=
  a.selfEmployment > 0 && a.age >= 18 && a.age < 61 && a.pension == 0 &&
  TaxKernel.K.«kzSelfEmploymentRegime».str j "ordinary" == "ordinary" &&
  months j > 0 && months j <= 12

/-- OSMS14(2)(3),28(3),(5),(7), both years: the ordinary active IP
fixed medical object applies to business losses too; suspension/inactivity exempt.
Held official versions and Russian words: owners/KZ/FIXES.md, 2026-11-28. -/
def activeMedicalProfile (a : Adult) (j : Json) : Bool :=
  a.selfEmployment != 0 && a.age >= 18 && a.age < 61 && a.pension == 0 &&
  TaxKernel.K.«kzSelfEmploymentRegime».str j "ordinary" == "ordinary" &&
  months j > 0 && months j <= 12 &&
  !TaxKernel.K.«kzOwnReportingSuspended».bool j && !TaxKernel.K.«kzOwnInactive».bool j

/-- OSMS art.28(3),(5): “пяти процентов”, “1,4-кратный минимальный размер”.
Art.28(7),26: explicit statutory exemption; twelve-month ordinary profile by default. -/
def medical (a : Adult) (j : Json) : Int :=
  if activeMedicalProfile a j && !TaxKernel.K.«kzOwnMedicalExempt».bool j then
    months j * divR .halfUp (500 * (14 * mzp / 10)) BP
  else 0

/-- Social Code arts.245(2),249(1)(2): “определяемый им самостоятельно”,
“но не более дохода, определяемого для целей налогообложения”.
An explicit declaration of one MZP below actual MZP income is the optional minimum election:
“они вправе уплачивать ... с 1-кратного размера минимальной заработной платы”. -/
def chosenMonthly? (a : Adult) (j : Json) : Option Int :=
  let declared := TaxKernel.K.«kzOwnMonthlyContributionIncome».int j (-1)
  if !ordinary a j || declared <= 0 then none else
  if declared * months j <= a.selfEmployment ||
      (a.selfEmployment < months j * mzp && declared == mzp) then some declared
  else none

def pensionBase? (a : Adult) (j : Json) : Option Int :=
  (chosenMonthly? a j).map fun declared => months j * min declared (50 * mzp)

/-- Social Code art.249(1)(2), both keys: “10 процентов” / “десяти процентов”.
Art.248(3) explicit statutory exemption; aggregate monthly basis-point amounts before annual whole-KZT rounding. -/
def pension (a : Adult) (j : Json) : Int :=
  if TaxKernel.K.«kzOwnPensionExempt».bool j then 0 else
  match pensionBase? a j with
  | none => 0
  | some annualBase => divR .halfUp (1000 * annualBase) BP

def fundBase? (a : Adult) (j : Json) : Option Int :=
  if !ordinary a j then none else
  if a.selfEmployment <= months j * mzp then some (months j * mzp) else
  (chosenMonthly? a j).map fun declared => months j * min (max declared mzp) (7 * mzp)

/-- Social Code art.244(1): “5 процентов”; art.245(2): “равная доходу,
определяемому для перечисления обязательных пенсионных взносов в свою пользу”,
monthly minimum one MZP and ceiling seven MZP. -/
def fund (a : Adult) (j : Json) : Int :=
  if TaxKernel.K.«kzOwnSocialInsuranceExempt».bool j then 0 else
  match fundBase? a j with
  | none => 0
  | some annualBase => divR .halfUp (500 * annualBase) BP

/-- National own social tax: 2025 TC485(2),486(2)-(3),488(1):
“в 2-кратном размере месячного расчетного показателя ... за себя”, less payable
Fund contributions, floored at zero; Budget141art9(4): “3 932 тенге”.
2026 TC555(2),556(4),557(3),558(2): “за себя – в 2-кратном размере”,
without Fund offset; Budget239art7(4): “4 325 тенге”. -/
def socialTaxDue? (year : Int) (a : Adult) (j : Json) : Option Int :=
  if !ordinary a j || TaxKernel.K.«kzOwnReportingSuspended».bool j then none else
  if year == 2025 then
    if !TaxKernel.K.«kzOwnSocialInsuranceExempt».bool j && (fundBase? a j).isNone then none
    else some (pos (months j * 2 * 3932 - fund a j))
  else if year == 2026 then some (months j * 2 * 4325)
  else none

def socialTaxCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let j := adultRaw g.household i
    match socialTaxDue? g.year a j with
    | some due => if due > 0 then
        [charge .payroll "Социальный налог (own account)" a.selfEmployment
          (fun _ => months j) (fun _ => due) (event := s!"adult {i + 1}")
          (bearer := .entity)
          (statute := if g.year == 2025 then
            "TC2017arts485(2),486(2)-(3),488(1); ordinary active IP own tax 2 MRP/month less payable Fund, minimum zero; 2025 Budget141art9(4) MRP3932"
           else
            "TC2025arts555(2),556(4),557(3),558(2); ordinary active IP own tax 2 MRP/month, no Fund offset; 2026 Budget239art7(4) MRP4325")]
      else []
    | none => []

def medicalFor (c : HouseholdLine) (a : Adult) (i : Nat) : Int := medical a (adultRaw c i)
def pensionFor (c : HouseholdLine) (a : Adult) (i : Nat) : Int := pension a (adultRaw c i)

def notes (c : HouseholdLine) : List String :=
  c.adults.zipIdx.flatMap fun (a, i) =>
    let j := adultRaw c i
    if a.selfEmployment < 0 then
      if activeMedicalProfile a j then
        [s!"adult {i + 1}: nonzero business loss is ordinary registered active IP activity over {months j} months; OSMS28(3),(5) fixed medical object applies independently of profit; own Fund/pension income conditions remain separate"]
      else [s!"adult {i + 1}: own medical payment outside the supported ordinary active IP profile; suspension, inactivity, statutory exemption and regime facts govern the charge"]
    else if a.selfEmployment == 0 then [] else
    if !ordinary a j then
      [s!"adult {i + 1}: own social payments unsupported outside ordinary active IP, age 18-60, no pension, 1-12 equal-income months; inactive-person and other-regime payments are not substituted"]
    else
      [s!"adult {i + 1}: selfEmployment is ordinary registered active IP income over {months j} equal months; statutory exemptions must be stated; contribution income is independently declared"] ++
      (if (chosenMonthly? a j).isNone && !TaxKernel.K.«kzOwnPensionExempt».bool j then
        [s!"adult {i + 1}: Social Code art.249(1)(2) own pension contribution requires a positive valid kzOwnMonthlyContributionIncome; no base is inferred from profit"]
       else []) ++
      (if a.selfEmployment > months j * mzp && (fundBase? a j).isNone && !TaxKernel.K.«kzOwnSocialInsuranceExempt».bool j then
        [s!"adult {i + 1}: Social Code art.245(2) own Social Fund contribution above the minimum band requires valid independently declared contribution income"]
       else [])

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let j := adultRaw g.household i
    let med := medical a j
    let soc := fund a j
    let opv := pension a j
    (if opv > 0 then
      [charge .sscEmployee "ОПВ (own account)" a.selfEmployment
        (fun _ => (pensionBase? a j).getD 0) (fun _ => opv) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .entity)
        (statute := "Social Code arts.248(3),(4)(1),249(1)(2); 2025/2026 ordinary IP 10% of declared income, 50-MZP monthly cap; minimum MZP election below minimum income is optional")]
     else []) ++
    (if soc > 0 then
      [charge .sscSelf "Социальные отчисления (own account)" a.selfEmployment
        (fun _ => (fundBase? a j).getD 0) (fun _ => soc) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .entity)
        (statute := "Social Code arts.243(2),244(1),245(2); 2025/2026 5 %, ordinary IP declared income with 1-7 MZP monthly bounds, MZP85,000; national budget 2025 art.9(1),2026 art.7(1)")]
     else []) ++
    (if med > 0 then
      [charge .sscSelf "ОСМС (own account)" a.selfEmployment
        (fun _ => months j * 14 * mzp / 10) (fun _ => med) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .entity)
        (statute := "OSMS Law arts.14,26,28(3),(5),(7); 2025/2026 ordinary active nonexempt IP 5 % of 1.4 MZP/month; MZP85,000, budget 2025 art.9(1),2026 art.7(1)")]
     else [])
end KzTax.OwnSocial
