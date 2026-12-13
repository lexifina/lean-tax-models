import ToGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tonga: employer National Retirement Benefits Fund contributions (OECD 2200)

- **2025**: retained unchanged as released (`families := []`, `absent := [.sscEmployer]`).
- **2026 (`family26`)**: National Retirement Benefits Fund Act (Cap. 8.08, Act 41 of 2010; commenced
  1 July 2011; amended by Act 25 of 2014; 2020 Revised Edition, version 3, commenced 4 December 2020),
  Attorney General's Office of Tonga official text
  (`https://ago.gov.to/cms/images/LEGISLATION/PRINCIPAL/2016/2016-0442/NationalRetirementBenefitsFundAct_3.pdf`,
  SHA-256 `b3b36cb9027a8ac5c0a57ee5625548e734262f2373a72ce84b06bd10a5e41bab`), confirmed current at
  2026-07-01 by AGO point-in-time list, 2025/2026 AGO Acts lists, and official NRBF website
  (`https://nrbf.to/`, © 2026):
  - **s. 2 ("employee")**: "aged 15 years or more and under the retirement age, not being a person of
    any of the description specified in the First Schedule, who works for an employer in Tonga under a
    contract of service or apprenticeship".
  - **s. 2 ("retirement age")**: "60 years or any older age up to 70 years which an employer notifies
    the Fund to be the retirement age for any of its employees".
  - **s. 19(1)**: "Subject to this Act, every employer having one or more employees, other than those
    in respect of whom the Board has issued a certificate of exemption, and his employees shall be liable
    to contribute to the Fund."
  - **s. 20(1)-(2)**: "A contribution consisting of both the employer’s contribution and the employee’s
    contribution shall be payable by the employer for each month in respect of the whole or part of which
    wages are payable to the employee and not otherwise." "The contribution shall be calculated on the
    amount of wages payable to such employee by such employer at the rates specified in the Second
    Schedule."
  - **s. 21(2)**: "Notwithstanding any contract to the contrary, the employer shall not be entitled to
    deduct the employer’s contribution from any wages payable to an employee or otherwise to recover it
    from him."
  - **Second Schedule (s. 20, Rates of Contribution)**: "Contribution rates payable by employers and
    employees shall not be less than the following percentages of each complete pa’anga of insurable
    earnings:" "After the first five years of this Act" (from 1 July 2016 onward, including 2026):
    Employers `7.5 per cent`, Employees `5 per cent`. No wage floor and no upper wage ceiling.
  - **Conditions**:
    - Age 15 to under retirement age 60 (or employer-notified 61–70) (s. 2): modelled via `adult.age`,
      `toNrbfNotifiedRetirementAge`, and `toNrbfAgeEligibleWages` at boundary ages 15 and limit
      (matching `ToGlobal.RetirementAge.eligible`).
    - First Schedule item 3 (public servants in Retirement Fund Act 1998 complying scheme): input flag
      (`toSector == "public"` exempts NRBF).
    - First Schedule items 1, 2, 4, 5, 6 (domestic/out-worker, casual worker, detained person,
      diplomat, non-Tongan with Board-approved equivalent overseas scheme) and s. 19(1) Board exemption
      certificate: not modelled.
    - s. 2 exclusions from "earnings" (overtime, gratuity, redundancy/termination payments,
      sickness/maternity/injury sums, travelling allowance, expense reimbursements) and voluntary excess
      contributions: not modelled.
-/

namespace ToGlobal.Social
open TaxKernel TaxKernel.Global Lean

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "National Retirement Benefits Fund Act 2010 (5 % + 5 %): provident fund credited to members' accounts, non-tax (OECD); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

/-- NRBF Act (Cap. 8.08) Second Schedule (from 1 July 2016 onward, in force 2026):
    employer minimum contribution rate = 7.5 per cent (`750` basis points) of each complete pa'anga of
    insurable earnings; no floor or upper ceiling. -/
def nrbfEmployerRate : Int := 750

/-- NRBF Act ss. 2, 19-20: age-eligible insurable wages in whole pa'anga for an adult
    (matches `ToGlobal.RetirementAge.eligible`). -/
def nrbfEligibleWages (adult : Adult) (facts : Json) : Int :=
  let wages := pos adult.wages
  if wages == 0 then 0 else
  let notified := TaxKernel.K.«toNrbfNotifiedRetirementAge».int facts
  let limit := if 60 < notified && notified ≤ 70 then notified.toNat else 60
  let age := adult.age
  let invalid := notified != 0 && (notified < 60 || 70 < notified)
  if invalid && 60 ≤ age && age ≤ 70 then 0
  else if age < 15 || limit < age then 0
  else if age == 15 || age == limit then
    let covered := TaxKernel.K.«toNrbfAgeEligibleWages».int facts
    if 0 < covered && covered ≤ wages then covered else 0
  else wages

/-- Employer NRBF contribution in whole pa'anga (`7.5 %` rounded down, matching `ToTax.nrbfRate`). -/
def nrbfEmployerYear (w : Int) : Int :=
  if w ≤ 0 then 0 else divR .down (nrbfEmployerRate * w) BP

private def nrbfEmployerStatute26 : String :=
  "National Retirement Benefits Fund Act (Cap. 8.08, 2020 Rev. Ed., in force 2026) ss. 2, 19(1), 20(1)-(2), 21(2), First Schedule, Second Schedule: employer contribution 7.5 per cent of each complete pa'anga of insurable earnings for employees aged 15 and under retirement age (60, or employer-notified 61-70); no wage floor or ceiling; public servants (First Schedule item 3, toSector=public) exempt"

/-- Tax year 2026: employer National Retirement Benefits Fund contribution (7.5 %, OECD 2200). -/
def family26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.companyOnly || g.household.str? "toSector" == some "public" then [] else
      let rawAdults := TaxKernel.K.«adults».arr g.household.raw
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        let base := nrbfEligibleWages a (rawAdults[k]?.getD Json.null)
        if base > 0 then
          some (charge .sscEmployer "National Retirement Benefits Fund (employer 7.5 %)" base pos
            nrbfEmployerYear (event := s!"adult {k + 1}")
            (level := .social) (bearer := .employer) (statute := nrbfEmployerStatute26))
        else none }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
#guard nrbfEmployerYear 15000 == 1125
#guard nrbfEmployerYear 30000 == 2250
#guard nrbfEmployerYear 60000 == 4500
#guard nrbfEmployerYear 150000 == 11250
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 30000 }] } } []).map (·.due) == [2250]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 14, wages := 15000 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 60, wages := 30000 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ age := 61, wages := 30000 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "p", household := { id := "p", adults := [{ age := 40, wages := 30000 }], raw := Json.mkObj [("toSector", Json.str "public")] } } []).map (·.due) == []
#guard (family26.run [] { id := "c", entity := .company, household := { id := "c", adults := [{ age := 40, wages := 30000 }] } } []).map (·.due) == []

-- provenance: statute (NRBF Act Cap. 8.08 s. 2 "\"employee\" means any person aged 15 years or more and under the retirement age", "\"retirement age\" means 60 years or any older age up to 70 years which an employer n[otifies]")
#guard nrbfEligibleWages { age := 14, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 0
#guard nrbfEligibleWages { age := 15, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 0
#guard nrbfEligibleWages { age := 15, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 4321
#guard nrbfEligibleWages { age := 16, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 30000
#guard nrbfEligibleWages { age := 59, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 30000
#guard nrbfEligibleWages { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 4321
#guard nrbfEligibleWages { age := 61, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (0 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (60 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 4321
#guard nrbfEligibleWages { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 30000
#guard nrbfEligibleWages { age := 61, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 4321
#guard nrbfEligibleWages { age := 62, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (61 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 70, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (70 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 4321
#guard nrbfEligibleWages { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (59 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 59, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (59 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (0 : Nat))]) == 30000
#guard nrbfEligibleWages { age := 70, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 60, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 71, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (71 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0
#guard nrbfEligibleWages { age := 71, wages := 30000 } (Json.mkObj [("toNrbfNotifiedRetirementAge", Lean.toJson (75 : Nat)), ("toNrbfAgeEligibleWages", Lean.toJson (4321 : Nat))]) == 0

end ToGlobal.Social
