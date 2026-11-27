import TaxKernel.Global2

/-!
# Canada and Ontario: household benefit eligibility at payment, 2025 and 2026 keys

The global model's reference household is an Ontario resident household whose tax returns are filed;
`benefitEligibility` on the household can state otherwise. Missing booleans keep those reference
facts. `children[]` are resident dependants under the input convention. The amounts are computed by
the separate year's PIT model; this layer checks eligibility, without changing any amount table.

Official federal Income Tax Act, s. 122.5(1)-(3), current to 29 October 2026,
https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html
"eligible individual ... has, before the specified month, attained the age of 19 years; or ... was ...
a parent who resided with their child ... married or in a common-law partnership";
"a non-resident person" is excluded at the beginning of the month; and s. 122.5(3) requires
an eligible individual "who files a return of income for the taxation year".
Section 122.61(1) also requires a return from the child benefit claimant and, if demanded, their partner.
Ontario Taxation Act, 2007, s. 104.11(4), Ontario e-Laws version from 1 July 2026,
https://www.ontario.ca/laws/statute/07t11
"The individual is resident in Ontario at the beginning of the specified month" and
"The individual and, if required by the Ontario Minister, the person who is the individual's
qualified relation ... have each filed a return of income". The conditions were enacted before
2025 and govern both years. CRA's Ontario benefit page fetched 26 November 2026 confirms the
return and residence conditions for the current payment period.

`returnFiled`, `residentCanadaAtPayment`, `ontarioReturnFiled`, `residentOntarioAtPayment`,
`primaryCaregiver`, and `childBenefitApplicationFiled` are input facts.
`imprisoned90Days` is a federal s. 122.5(2)(b) exclusion, default false. Missing positive facts
retain the model's stated Ontario resident filer convention; callers can set each to false.
-/

namespace CaGlobal.BenefitConditions
open Lean TaxKernel TaxKernel.Global

def eligibility (c : Canon) : Json := c.raw.getObjValD "benefitEligibility"

-- ITA s.122.5(1)(b)(ii): the existing cohabiting flag declares common-law partnership (both year keys).
def eligibleAge (c : Canon) : Bool :=
  c.adults.any (fun a => decide (19 ≤ a.age)) || c.married ||
    (c.bool? "cohabiting").getD false || !c.children.isEmpty

def adjust (c : Canon) (j : Json) : Json :=
  let f := eligibility c
  let canada := boolField f "residentCanadaAtPayment" true
  let ontario := canada && boolField f "residentOntarioAtPayment" true
  let excluded := boolField f "imprisoned90Days" false
  let fedOk := eligibleAge c && canada && !excluded && boolField f "returnFiled" true
  let ontOk := fedOk && ontario && boolField f "ontarioReturnFiled" true
  -- ITA122.6 eligibleindividual requires resident child-care facts; ITA122.5(2)(b) prison exclusion
  -- applies to GST only. Ontario104(1)/(4) follows CCBeligibility. Retain primarycare and filing checks.
  let childOk := canada && boolField f "returnFiled" true &&
    boolField f "primaryCaregiver" true && boolField f "childBenefitApplicationFiled" true
  if fedOk && ontOk && childOk then j else
    let d := j.getObjValD "detail"
    let gst := if fedOk then intField d "gstCreditCents" else 0
    let ostc := if ontOk then intField d "ostcCents" else 0
    let ccb := if childOk then intField d "ccbCents" else 0
    let ocb := if childOk && ontario && boolField f "ontarioReturnFiled" true then intField d "ocbCents" else 0
    let cents := gst + ostc + ccb + ocb
    let benefits := divR .halfUp cents 100
    let d' := ((((d.setObjVal! "gstCreditCents" (toJson gst)).setObjVal! "ostcCents" (toJson ostc)).setObjVal! "ccbCents" (toJson ccb)).setObjVal! "ocbCents" (toJson ocb)).setObjVal! "benefitsCents" (toJson cents)
    (j.setObjVal! "benefits" (toJson benefits)).setObjVal! "detail" d'

def withConditions (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => adjust c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withConditions d.base, years := d.years.map withConditions }

end CaGlobal.BenefitConditions
