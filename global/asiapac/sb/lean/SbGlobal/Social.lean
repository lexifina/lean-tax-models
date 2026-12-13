import SbGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Solomon Islands: employer National Provident Fund contributions (OECD 2200)

- **2025**: retained unchanged as released (`families := []`, `absent := [.sscEmployer]`).
- **2026 (`family26`)**: Solomon Islands National Provident Fund Act (Cap. 109), Attorney General
  authorised reprint as in force 5 February 2024
  (`https://attorneygenerals.gov.sb/wp-content/uploads/2024/10/Solomon-Islands-National-Provident-Fund-Act-Cap.-109-v5_as-at-050224.pdf`,
  SHA-256 `d4056fbec9ee156fd37f00839adff7391f9adf885b2df3f3dff73a7fbef7c497`), confirmed unchanged
  for 2026 by SINPF official pages (`https://sinpf.org.sb/index.php/i-am-a-member/about-contributions-interest-rates.html`
  and `https://www.sinpf.org.sb/employers/contribution-rates/`, © 2026) and Parliament's 2025/2026 Acts lists:
  - **s. 13(1)**: "Every employer shall pay to the Fund in respect of each of his employees in every month
    during which such employee is employed by him and in the month following the termination of such
    employment a contribution calculated upon the amount of wages payable to such employee by such employer
    for the preceding month at the appropriate rates set out in the Second Schedule: Provided that: (a) no
    contribution shall be payable in any one month for an employee who in the preceding month: (i) earned
    less than $20.00; or (ii) worked for fewer than 6 days;"
  - **s. 13(2)**: "an employer who pays a contribution in respect of any employee in accordance with the
    provisions of subsection (1) shall, subject to section 15, be entitled to recover from the wages of
    such employee, and not otherwise, the portion of such contribution shown in the Second Schedule to be
    so recoverable."
  - **Second Schedule (Rates of Contributions, s. 13)**: "The monthly contribution by an employer under
    section 13(1) shall be twelve and one half cents in respect of each complete dollar in the amount of
    the wages of the employee for the preceding month, provided that for the total amount payable in
    respect of each employee for a month a half cent shall be rounded up to the next complete cent, and
    the amount which the employer may recover under section 13(2) from the employee's wages for the
    preceding month shall be five cents in respect of each complete dollar in the amount of such wages."
  - Net employer share per month on `D` complete dollars of monthly wages:
    `((25 * D + 1) / 2) - 5 * D = (15 * D + 1) / 2` cents (7.5 cents per complete dollar, half-cent
    rounded up to the next complete cent). No upper wage ceiling.
  - **Conditions**:
    - Monthly earnings `< $20.00` (s. 13(1)(a)(i)): modelled (`mCents < 2000 → 0`).
    - `< 6` days worked in month (s. 13(1)(a)(ii)): input flag (`sbNpfPayrollMonths` on adult);
      equal-month annual estimate assumes ordinary full-month employment (`≥ 6` days).
    - First Schedule item 1 ("Any child under the age of fourteen years"): modelled (`a.age ≥ 14`;
      omitted age defaults to 40 in `TaxKernel.HouseholdLine`).
    - First Schedule items 2–3 (outworkers; detained persons): not modelled.
    - s. 2 reimbursement exclusion from wages & voluntary excess contributions: not modelled.
-/

namespace SbGlobal.Social
open TaxKernel TaxKernel.Global Lean

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "National Provident Fund Act (Cap. 109) (employer 7.5 %): provident fund credited to members' accounts, non-tax (OECD); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

/-- SINPF Act (Cap. 109) s. 13(1)-(2), Second Schedule: net employer monthly contribution in cents
    (`7.5` cents per complete dollar, half-cent rounded up; `0` if monthly earnings `< $20.00`). -/
def npfEmployerMonthCents (mCents : Int) : Int :=
  if mCents < SbTax.npfMinMonth * 100 then 0
  else (15 * (mCents / 100) + 1) / 2

/-- Equal-month annual employer NPF contribution in whole SBD (rounded down, matching `SbTax.npfYear`). -/
def npfEmployerYear (w : Int) : Int :=
  if w ≤ 0 then 0 else divR .down (perPeriod 12 npfEmployerMonthCents (w * 100)) 100

private def npfWhole (row : Json) (key : String) : Except String Int := do
  match ← row.getObjVal? key with
  | .num number =>
    let scale := (10 : Int) ^ number.exponent
    if number.mantissa ≥ 0 && number.mantissa % scale == 0 then return number.mantissa / scale
    throw s!"{key} must be a nonnegative integer"
  | _ => throw s!"{key} must be a nonnegative integer"

/-- Per-employer monthly payroll schedule (`sbNpfPayrollMonths`): `(totalEmployerCents, totalWageDollars)`. -/
private def npfEmployerPayroll (value : Json) : Except String (Int × Int) := do
  let .arr months := value | throw "expected a complete array of ordinary payroll months"
  let mut seen : List (String × Int) := []
  let mut totalCents := 0
  let mut totalWages := 0
  for row in months do
    let .str employer ← row.getObjVal? TaxKernel.K.«employer».name | throw "missing employer identifier"
    let month ← npfWhole row "month"
    let days ← npfWhole row "daysWorked"
    let earned ← npfWhole row "earnedCents"
    let wages ← npfWhole row "statutoryWageDollars"
    if employer.isEmpty || month < 1 || month > 12 || days > 31 then
      throw "invalid employer, month or days worked"
    if seen.contains (employer, month) then throw "duplicate employer and month"
    seen := (employer, month) :: seen
    totalWages := totalWages + wages
    if days ≥ 6 && earned ≥ SbTax.npfMinMonth * 100 then
      totalCents := totalCents + (15 * wages + 1) / 2
  return (totalCents, totalWages)

private def npfEmployerStatute26 : String :=
  "Solomon Islands National Provident Fund Act (Cap. 109) (AG reprint as in force 5 Feb 2024, in force 2026) ss. 2, 13(1)-(2), First Schedule item 1 (exempt under age 14), Second Schedule: total employer contribution 12.5 cents per complete dollar of monthly wages (half-cent rounded up), less 5 cents recoverable from employee = net 7.5 cents per complete dollar; exempt if monthly earnings < $20.00 or < 6 days worked; no upper wage ceiling"

/-- Tax year 2026: employer National Provident Fund contribution (7.5 % net of employee recovery, OECD 2200). -/
def family26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let rawAdults := TaxKernel.K.«adults».arr g.household.raw
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        if a.age < 14 then none
        else
          match (rawAdults[k]?.getD Json.null).getObjVal? TaxKernel.K.«sbNpfPayrollMonths».name with
          | .ok value =>
            match npfEmployerPayroll value with
            | .ok (cents, wageDollars) =>
              let base := if a.wages > 0 then a.wages else wageDollars
              some (charge .sscEmployer "National Provident Fund (employer 7.5 %)" base pos
                (fun _ => divR .down cents 100) (event := s!"adult {k + 1}")
                (level := .social) (bearer := .employer) (statute := npfEmployerStatute26))
            | .error _ => none
          | .error _ =>
            if a.wages > 0 then
              some (charge .sscEmployer "National Provident Fund (employer 7.5 %)" a.wages pos
                npfEmployerYear (event := s!"adult {k + 1}")
                (level := .social) (bearer := .employer) (statute := npfEmployerStatute26))
            else none }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
#guard npfEmployerMonthCents 1999 == 0
#guard npfEmployerMonthCents 2000 == 150
#guard npfEmployerMonthCents 2100 == 158
#guard npfEmployerYear 200 == 0
#guard npfEmployerYear 240 == 18
#guard npfEmployerYear 15040 == 1127
#guard npfEmployerYear 30080 == 2255
#guard npfEmployerYear 60160 == 4511
#guard npfEmployerYear 150400 == 11279
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 30080 }] } } []).map (·.due) == [2255]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 13, wages := 15040 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "c", entity := .company, household := { id := "c", adults := [{ age := 40, wages := 30080 }] } } []).map (·.due) == []

end SbGlobal.Social
