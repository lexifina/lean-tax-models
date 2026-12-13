import BtGlobal.Pit

/-!
# Bhutan 2025/2026: employer pension/provident contribution scope (2200)

MoF notification 19 July 2023, Schedule I clause 103(1): "contribution from the
Government shall be 15% of the basic pay"; clause 103(2): "contribution from the
public servants shall be 11% of the basic pay". Clause 105 maintains the scheme
"at the existing level until revised and notified by the Government".
These are public-service provisions, not a universal employer rate on total wages.
For the unspecified public-service scheme, 2025/2026 contribution rates and salary
base remain unread. The separate covered private-employment minimum is defined below. No rate is inferred or carried forward. Official source and conditions:
owners/BT/EMPLOYER_CONTRIBUTION_SCOPE.md. PDF SHA256:
e611625666b1b65441c7d3a578d233a64d401897fa33025db993ebb52aa54c58
https://mof.gov.bt/wp-content/uploads/2023/07/Pay-Structure-Reform-Pay-Revision-Notification-July-2023.pdf
-/

namespace BtGlobal.Social
open TaxKernel TaxKernel.Global

/-- Regulation on Working Conditions 2022 s.225: "minimum of 5%" of monthly basic wage.
National Bhutan; s.3 commenced 1 January 2022; applies in 2025 and 2026.
Ss.222-224 require the authorised PF scheme and participation after probation.
Held official PDF: owners/BT/law/working_conditions2022_archive.pdf.gz;
SHA256 59e3a1a9d4643b133011b01cb5f0fbce279be60b465ca1b5d49a3a5975588645;
https://www.moice.gov.bt/wp-content/uploads/2022/06/Regulation-on-Working-Conditions-2022.pdf
Definition p.83: basic wage excludes "overtime, allowances and other benefits".
Scenario convention shared with employeePf: covered private employment after probation;
wages are annual basic wage, unless btPFBasic1/2 supplies that base. btPFApplicable1/2=0
excludes persons outside this scope or not participating. Higher employer contributions
and public-service scheme rates are not inferred from the employee's actual contribution.
The existing whole-BTN half-up representation is retained; no statutory rounding rule is asserted. -/
def employerBasic (c : HouseholdLine) (k : Nat) : Int :=
  let suffix := if k = 0 then "1" else "2"
  let a := (c.adults[k]?).getD {}
  pos ((c.int? ("btPFBasic" ++ suffix)).getD a.wages)

def employerPf (c : HouseholdLine) (k : Nat) : Int :=
  let suffix := if k = 0 then "1" else "2"
  if (c.int? ("btPFApplicable" ++ suffix)).getD 1 == 0 then 0 else
    divR .halfUp (500 * employerBasic c k) BP -- s.225: "minimum of 5%"; whole-BTN representation.

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer], run := fun _ g _ =>
      if g.entity == .company then [] else
        g.household.adults.zipIdx.filterMap fun (_, k) =>
          let due := employerPf g.household k
          if due <= 0 then none else
            some (flatCharge .sscEmployer "Employer provident fund contribution (minimum)" due
              (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
              (base := employerBasic g.household k)
              (statute := "Regulation on Working Conditions 2022 ss.3,222-225: each employer and employee contributes a minimum of 5% of monthly basic wage; covered participating private employment, 2025 and 2026")) }

def families : List Family := [fam0]

def absent : List Absent := []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then
    ["employer provident contributions on company payroll: not computed; the household rule requires basic wage and covered participation for each employee (Regulation on Working Conditions 2022 ss.222-225)"]
  else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
      s!"adult {k + 1}: employer provident fund minimum under Regulation on Working Conditions 2022 ss.222-225 assumes covered private employment after probation and annual basic wages. btPFApplicable1/2=0 excludes other regimes or pre-participation employment; btPFBasic1/2 supplies basic wage excluding overtime, allowances and benefits. Higher employer contributions and public-service scheme rates remain uncomputed; whole-BTN half-up representation retained"

/- hand arithmetic: s.225 minimum 5 % of basic wage 1,234,567 = 61,728.35 -> 61,728 (whole BTN, half-up) -/
-- provenance: statute (Regulation on Working Conditions 2022 s.225 "a minimum of 5%")
#guard employerPf { id := "a", adults := [{ wages := 1234567 }] } 0 == 61728

end BtGlobal.Social
