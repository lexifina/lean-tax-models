import IeGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ireland, national, 2026: separately reported ordinary employer retirement
contributions under Act No. 20 of 2024 ss. 47, 57-59 and 61. Official enacted
9 July 2024 PDF: https://www.irishstatutebook.ie/pdf/2024/en.act.2024.0020.pdf,
SHA256 76ad01c2ebdbcc56562df9839e56f19dc226ef9ef93a1156d3e045b217c1eb48.
SI439/2025 art.2(b) commences the contribution chapters on 1 January 2026.

Optional household.employerRetirementPayments records state actual contributing
status and exempt-employment status, receipt of the payroll notification, gross
pay notified under s.47, and all-nonexempt-employment gross before the payment
date. ordinaryPayment=true means no adjustment/refund/error, contribution
shortfall, ended-employment payment or systems-failure case. Other such cases
are unclassified. Each participant has only one represented payment per date;
other payments on that date require further notification facts.

Output pit.employerRetirementPayments reports exact, unrounded contributions
separately from tax charges. Settlement rounding and OECD classification are
not represented. No wages/age-based enrolment determination is made here. -/

namespace IeGlobal.EmployerRetirement
open Lean TaxKernel TaxKernel.Global

def int? (j : Json) (key : String) : Option Int :=
  (j.getObjValAs? Int key).toOption

def bool? (j : Json) (key : String) : Option Bool :=
  (j.getObjValAs? Bool key).toOption

def str (j : Json) (key : String) : String :=
  ((j.getObjValAs? String key).toOption).getD ""

-- Act20/2024 s.61(1)(a): "for a payment of emoluments in years 1 to 3, 1.5 per cent";
-- s.47 years1to3 begins at commencement; SI439/2025 art.2(b): 1 January 2026.
def employerRateBp : Int := 150
-- Act20/2024 s.58(3): "in all employments that are not exempt employments ... exceeds €80,000".
def annualGrossCapCents : Int := 80000 * 100

def paymentBaseCents (gross before : Int) : Int :=
  min (pos gross) (pos (annualGrossCapCents - before))

/-- Exact EUR amount; cent-denominated gross times a basis-point rate has six
places. Do not invent a payroll cent-rounding instruction. -/
def exactEuro (numerator : Int) : Json :=
  Json.num { mantissa := numerator, exponent := 6 }

def identity (j : Json) : List (String × Json) :=
  [("person", j.getObjValD TaxKernel.K.«person».name), ("employer", j.getObjValD TaxKernel.K.«employer».name),
   ("date", j.getObjValD TaxKernel.K.«date».name), ("currency", toJson ("EUR" : String))]

def unknown (j : Json) (reason : String) : Option Int × Json :=
  (none, Json.mkObj (identity j ++ [("status", toJson ("unsupported" : String)),
    ("reason", toJson reason)]))

def known (j : Json) (base numerator : Int) (status : String) : Option Int × Json :=
  (some numerator, Json.mkObj (identity j ++ [("status", toJson status),
    ("contributionBaseCents", toJson base), ("employerContributionExact", exactEuro numerator),
    ("statute", toJson ("Act No.20 of2024 ss.47,57-59,61(1)(a); SI439/2025 art.2(b)" : String))]))

def validDate (year : Nat) (j : Json) : Bool :=
  -- Act20/2024 s.2: financial year is "co-extensive with a calendar year".
  (TaxKernel.K.«date».str j).length == 10 && (TaxKernel.K.«date».str j).startsWith (toString year ++ "-") && (dayOfYear? year (TaxKernel.K.«date».str j)).isSome

/-- A supplied cap history cannot omit earlier nonexempt payments in these
same records. History can also include payments outside this input list. -/
def recordedGrossBefore (year : Nat) (xs : Array Json) (j : Json) : Int :=
  isum ((xs.toList.filter fun q => int? q "person" == int? j "person" &&
    bool? q "exemptEmployment" == some false && validDate year q &&
    TaxKernel.K.«date».str q < TaxKernel.K.«date».str j).map fun q => pos ((int? q "grossPayCents").getD 0))

/-- L057 (reviewer D15 2026-12-12): the payment's employer identifier: the given text, else not read (`none`: absent,
empty or not text). The identifier is free text and is compared with nothing; a given value that is not text is
reported under `"assumedInputs"` (`employerNotes`). -/
def employerId? (j : Json) : Option String :=
  ((j.getObjValAs? String TaxKernel.K.«employer».name).toOption).filter (!·.isEmpty)

-- provenance: property (L057 reviewer D15: the reader is the old empty-text test, on text, empty, absent and non-text values)
#guard [Json.mkObj [("employer", "E1")], Json.mkObj [("employer", "")], Json.mkObj [], Json.mkObj [("employer", true)],
    Json.mkObj [("employer", (3 : Int))]].all fun j => (employerId? j).isNone == (str j TaxKernel.K.«employer».name == "")

def assess (c : HouseholdLine) (xs : Array Json) (j : Json) : Option Int × Json :=
  if !validDate c.year j then unknown j "A valid payment date in the represented calendar year is required."
  else if c.year == 2025 then known j 0 0 "notInForce"
  else if c.year != 2026 then unknown j "Contribution rates outside 2026 are not read by this layer."
  else if (employerId? j).isNone then unknown j "The employment's employer identifier is required."
  else if bool? j "payrollNotificationReceived" != some true ||
      bool? j "grossPayNotified" != some true || bool? j "ordinaryPayment" != some true ||
      bool? j "onlyPaymentForPersonOnDate" != some true then
    unknown j "Actual payroll notification, notified gross, ordinary payment facts and one payment per person/date are required."
  else if (xs.toList.filter fun q => int? q "person" == int? j "person" &&
      TaxKernel.K.«date».str q == TaxKernel.K.«date».str j).length != 1 then
    unknown j "Multiple payments for one person on the same date require additional notification facts."
  else match int? j "person", int? j "grossPayCents", int? j "allEmploymentGrossBeforeDateCents",
      bool? j "contributingParticipant", bool? j "exemptEmployment" with
    | some person, some gross, some before, some contributing, some exempt =>
      if person < 0 || person >= c.adults.length || gross < 0 || before < 0 then
        unknown j "An existing adult and nonnegative notified gross/history amounts are required."
      else if before < recordedGrossBefore c.year xs j then
        unknown j "The declared all-employment history omits an earlier represented nonexempt payment."
      else if !contributing || exempt then known j 0 0 "zero"
      else
        let base := paymentBaseCents gross before
        known j base (base * employerRateBp) "computed"
    | _, _, _, _, _ => unknown j "Person, gross/history in cents, actual contributing status and actual exemption status are required."

def result (c : HouseholdLine) (xs : Array Json) : Json :=
  let assessed := xs.toList.map (assess c xs)
  let complete := assessed.all (fun p => p.1.isSome)
  let subtotal := isum (assessed.filterMap (·.1))
  Json.mkObj ([("records", toJson (assessed.map (·.2))), ("complete", toJson complete),
    ("knownSubtotalExact", exactEuro subtotal),
    ("scope", toJson ("Ordinary notified employer contributions; exact amounts exclude settlement rounding and tax classification." : String))]
    ++ if complete then [("totalExact", exactEuro subtotal)] else [])

def enrich (c : HouseholdLine) (j : Json) : Json :=
  match (c.raw.getObjVal? TaxKernel.K.«employerRetirementPayments».name).toOption with
  | none => j
  | some (.arr xs) => j.setObjVal! TaxKernel.K.«employerRetirementPayments».name (result c xs)
  | some _ => j.setObjVal! TaxKernel.K.«employerRetirementPayments».name
      (Json.mkObj [("complete", toJson false),
        ("reason", toJson ("employerRetirementPayments must be an array of actual payment records." : String))])

/-- L057 (reviewer D15): each payment record whose `employer` is given but is not text (`employerId?`), for
`"assumedInputs"`. -/
def employerNotes (g : CanonGlobal) : List String :=
  match g.household.raw.getObjVal? TaxKernel.K.«employerRetirementPayments».name with
  | .ok (.arr xs) => xs.toList.zipIdx.filterMap fun (j, i) =>
      match j.getObjVal? TaxKernel.K.«employer».name with
      | .ok (.str _) | .ok .null | .error _ => none
      | .ok v => some s!"employerRetirementPayments[{i}].employer {v.compress} is not an employer identifier (text): the payment is not computed"
  | _ => []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => enrich c (m.pit args c),
           inputNotes := fun g => m.inputNotes g ++ employerNotes g }  -- L057 (reviewer D15): non-text employer identifiers, reported

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

-- Act20/2024 s.58(3): preserve the ordinary base below the limit and only
-- exclude the excess; prior nonexempt gross applies across employments.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard paymentBaseCents 7999999 0 == 7999999
#guard paymentBaseCents 8000001 0 == 8000000
#guard paymentBaseCents 200000 7900000 == 100000
#guard paymentBaseCents 200000 8000000 == 0

end IeGlobal.EmployerRetirement
