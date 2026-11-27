import TaxKernel.Global

/-! National Kazakhstan own-account social payments, 2025 and 2026.
Held official versions, hashes, Russian quotes and condition map:,
2026-11-28 pre-edit review of Social Code arts.243-245 and OSMS Law arts.14,26,28.
Positive selfEmployment keeps the ordinary active IP/equal-month income convention.
Chosen bases above the minimum and other regimes are unsupported, never inferred.
-/
namespace KzTax.OwnSocial
open TaxKernel TaxKernel.Global Lean

/-- Both budgets: “минимальный размер заработной платы – 85 000 тенге”;
2025 Law141-VIII art.9(1), 2026 Law239-VIII art.7(1). -/
def mzp : Int := 85000

def adultRaw (c : Canon) (i : Nat) : Json := (arrField c.raw "adults")[i]?.getD Json.null

def months (j : Json) : Int := intField j "kzOwnActiveMonths" 12

def ordinary (a : Adult) (j : Json) : Bool :=
  a.selfEmployment > 0 && a.age >= 18 && a.age < 61 && a.pension == 0 &&
  strField j "kzSelfEmploymentRegime" "ordinary" == "ordinary" &&
  months j > 0 && months j <= 12

/-- OSMS art.28(3),(5): “пяти процентов”, “1,4-кратный минимальный размер”.
Art.28(7),26: explicit statutory exemption; twelve-month ordinary profile by default. -/
def medical (a : Adult) (j : Json) : Int :=
  if ordinary a j && !boolField j "kzOwnMedicalExempt" then
    months j * divR .halfUp (500 * (14 * mzp / 10)) BP
  else 0

/-- Social Code art.244(1): “5 процентов”; art.245(2): below the minimum,
“уплачивают социальные отчисления в свою пользу с минимального размера”.
Only the determined minimum band is computed; chosen bases above it are not inferred. -/
def fund (a : Adult) (j : Json) : Int :=
  if ordinary a j && !boolField j "kzOwnSocialInsuranceExempt" &&
      a.selfEmployment <= months j * mzp then
    months j * divR .halfUp (500 * mzp) BP
  else 0

def medicalFor (c : Canon) (a : Adult) (i : Nat) : Int := medical a (adultRaw c i)

def notes (c : Canon) : List String :=
  c.adults.zipIdx.flatMap fun (a, i) =>
    if a.selfEmployment <= 0 then [] else
    let j := adultRaw c i
    if !ordinary a j then
      [s!"adult {i + 1}: own social payments unsupported outside ordinary active IP, age 18-60, no pension, 1-12 equal-income months; inactive-person and other-regime payments are not substituted"]
    else
      [s!"adult {i + 1}: selfEmployment is ordinary registered active IP income over {months j} equal months; statutory exemptions must be stated; chosen OPV base is not inferred"] ++
      (if a.selfEmployment > months j * mzp && !boolField j "kzOwnSocialInsuranceExempt" then
        [s!"adult {i + 1}: Social Code art.245(2) own Social Fund contribution above the minimum band requires the independently chosen contribution income"]
       else [])

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let j := adultRaw g.household i
    let med := medical a j
    let soc := fund a j
    (if soc > 0 then
      [charge .sscSelf "Социальные отчисления (own account)" a.selfEmployment
        (fun _ => months j * mzp) (fun _ => soc) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .entity)
        (statute := "Social Code arts.243(2),244(1),245(2); 2025/2026 5 %, ordinary IP positive income at/below 85,000 KZT/month minimum; national budget 2025 art.9(1),2026 art.7(1)")]
     else []) ++
    (if med > 0 then
      [charge .sscSelf "ОСМС (own account)" a.selfEmployment
        (fun _ => months j * 14 * mzp / 10) (fun _ => med) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .entity)
        (statute := "OSMS Law arts.14,26,28(3),(5),(7); 2025/2026 ordinary active nonexempt IP 5 % of 1.4 MZP/month; MZP85,000, budget 2025 art.9(1),2026 art.7(1)")]
     else [])
end KzTax.OwnSocial
