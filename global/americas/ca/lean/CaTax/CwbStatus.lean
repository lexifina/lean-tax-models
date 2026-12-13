import TaxKernel.Canon
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Canada basic CWB eligibility, native 2025 and 2026 years. 
Official Income Tax Act s.122.7(1), current 2026-10-29, amended 2026-06-18:
https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html
Held law/I-3.3.txt SHA25623e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
Eligible individual: "resident in Canada throughout the taxation year", year-end age 19,
cohabiting spouse/common-law partner, or parent of a co-resident child.
Eligible dependant: "under the age of 19 years" and "was not an eligible individual".
Ineligible individual: s.149(1)(a)/(b) status, full-time designated-institution study
"for a total of more than 13 weeks" except with an eligible dependant, or imprisonment
"for a period of at least 90 days during the taxation year".
Section122.7(2): claimant "who files a return of income"; calculation includes only an
eligible spouse's income. Section122.7(5)/(10): one claimant/child assignment.

Adult facts: caCwbNotResidentThroughoutYear (after statutory deeming),
caCwbTaxExemptOfficial (s.149(1)(a)/(b)), caCwbFullTimeStudyWeeks (total at designated
institutions), caCwbPrisonPeriodDays (one qualifying period during the taxation year),
caCwbNoReturnFiled, caCwbNoResidentChild. Missing/false/zero retains the resident-filer
reference; these facts concern the taxation year, independently of GST payment-month facts.
Child caCwbEligibleDependant positively declares s.122.7(1) child/co-residence/non-eligible
individual and claimant-assignment facts for age18. Existing under18 reference stays;
caCwbEligibleIndividual or caCwbNotResidentChild declares a contrary child fact.
Children are assigned to the first unpartnered adult; partnered adults are resident parents
under the reference unless caCwbNoResidentChild states otherwise. No identity/designation
decision, citizenship, death/bankruptcy calculation or disability/advance CWB is inferred.
The callback supplies the separately published year's amounts; no amount table changes here.
-/
namespace CaCwbStatus
open TaxKernel Lean

def adult (c : HouseholdLine) (i : Nat) : Json :=
  ((TaxKernel.K.«adults».arr c.raw).toList).getD i Json.null

def above (j : Json) (key : String) (bound : Int) (inclusive : Bool := false) : Bool :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let b := bound * (10 : Int) ^ n.exponent
    if inclusive then n.mantissa >= b else n.mantissa > b
  | _ => false

/-- The raw JSON of child `k` (`null` when the household was built without raw input: no child flags declared). -/
def rawChild (c : HouseholdLine) (k : Nat) : Json :=
  ((TaxKernel.K.«children».arr c.raw).toList).getD k Json.null

/-- Some child of the household lives with the adult (s. 122.7(1) "eligible individual" (c)): the children are the
typed `c.children`; the raw input can only flag one as not resident. (Before 11 Dec the children were counted from
the raw input alone, so a household built without raw JSON had no resident child and a single parent got the
single CWB.) -/
def residentChild (c : HouseholdLine) (spouses : Bool) (i : Nat) : Bool :=
  (spouses || i == 0) &&
    (List.range c.children.length).any (fun k =>
      !TaxKernel.K.«caCwbNotResidentChild».bool (rawChild c k)) &&
    !TaxKernel.K.«caCwbNoResidentChild».bool (adult c i)

def dependant (c : HouseholdLine) (spouses : Bool) (i : Nat) : Bool :=
  residentChild c spouses i &&
    c.children.zipIdx.any (fun (child, k) =>
      let j := rawChild c k
      child.age < 19 && !TaxKernel.K.«caCwbEligibleIndividual».bool j &&
      !TaxKernel.K.«caCwbNotResidentChild».bool j &&
      (child.age < 18 || TaxKernel.K.«caCwbEligibleDependant».bool j))

def eligible (c : HouseholdLine) (spouses : Bool) (i : Nat) : Bool :=
  let a := adult c i
  let age := (c.adults.getD i {}).age
  (age >= 19 || spouses || residentChild c spouses i) &&
    !TaxKernel.K.«caCwbNotResidentThroughoutYear».bool a &&
    !TaxKernel.K.«caCwbTaxExemptOfficial».bool a &&
    !above a "caCwbPrisonPeriodDays" 90 true &&
    !(above a "caCwbFullTimeStudyWeeks" 13 && !dependant c spouses i)

def filed (c : HouseholdLine) (i : Nat) : Bool := !TaxKernel.K.«caCwbNoReturnFiled».bool (adult c i)

def calculate (c : HouseholdLine) (spouses : Bool) (wi ani : List Int) (fallback : Int)
    (formula : Bool → List Int → List Int → Int) : Int :=
  if c.year != 2025 && c.year != 2026 then fallback else
  let es := (List.range wi.length).filter (eligible c spouses)
  if spouses && es.length == 2 then
    if es.any (filed c) then formula true wi ani else 0
  else
    (es.map fun i =>
      if filed c i then formula (dependant c spouses i) [wi.getD i 0] [ani.getD i 0]
      else 0).foldl (· + ·) 0

end CaCwbStatus
