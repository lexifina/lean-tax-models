import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Canada and Ontario: household benefit eligibility at payment, 2025 and 2026 keys

The global model's reference household is an Ontario resident household whose tax returns are filed;
`benefitEligibility` on the household can state otherwise. Missing booleans keep those reference
facts. `children[]` are resident dependants under the input convention. The amounts are computed by
the separate year's PIT model; this layer checks eligibility, without changing any amount table.

Official federal Income Tax Act, s. 122.5(1)-(3), current to 29 October 2026,
https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html, held as ca/law/I-3.3.txt:
"eligible individual ... has, before the specified month, attained the age of 19 years; or ... was ...
a parent who resided with their child ... married or in a common-law partnership";
"a non-resident person" is excluded at the beginning of the month; and s. 122.5(3) requires
an eligible individual "who files a return of income for the taxation year".
Section 122.61(1) also requires a return from the child benefit claimant and, if demanded, their partner.
Ontario Taxation Act, 2007, s. 104.11(4), Ontario e-Laws version from 1 July 2026,
https://www.ontario.ca/laws/statute/07t11, held as ca/law/on_07t11.txt:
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

def eligibility (c : HouseholdLine) : Json := c.raw.getObjValD TaxKernel.K.«benefitEligibility».name

-- ITA s.122.5(1)(b)(ii): the existing cohabiting flag declares common-law partnership (both year keys).
def eligibleAge (c : HouseholdLine) : Bool :=
  c.adults.any (fun a => decide (19 ≤ a.age)) || c.married ||
    (c.bool? "cohabiting").getD false || !c.children.isEmpty

def adjust (c : HouseholdLine) (j : Json) : Json :=
  let f := eligibility c
  let canada := TaxKernel.K.«residentCanadaAtPayment».bool f true
  let ontario := canada && TaxKernel.K.«residentOntarioAtPayment».bool f true
  let excluded := TaxKernel.K.«imprisoned90Days».bool f false
  let fedOk := eligibleAge c && canada && !excluded && TaxKernel.K.«returnFiled».bool f true
  let ontOk := fedOk && ontario && TaxKernel.K.«ontarioReturnFiled».bool f true
  -- ITA122.6 eligibleindividual requires resident child-care facts; ITA122.5(2)(b) prison exclusion
  -- applies to GST only. Ontario104(1)/(4) follows CCBeligibility. Retain primarycare and filing checks.
  let childOk := canada && TaxKernel.K.«returnFiled».bool f true &&
    TaxKernel.K.«primaryCaregiver».bool f true && TaxKernel.K.«childBenefitApplicationFiled».bool f true
  if fedOk && ontOk && childOk then j else
    let d := j.getObjValD TaxKernel.K.«detail».name
    let gst := if fedOk then TaxKernel.K.«gstCreditCents».int d else 0
    let ostc := if ontOk then TaxKernel.K.«ostcCents».int d else 0
    let ccb := if childOk then TaxKernel.K.«ccbCents».int d else 0
    let ocb := if childOk && ontario && TaxKernel.K.«ontarioReturnFiled».bool f true then TaxKernel.K.«ocbCents».int d else 0
    let cents := gst + ostc + ccb + ocb
    let benefits := divR .halfUp cents 100
    let d' := ((((d.setObjVal! TaxKernel.K.«gstCreditCents».name (toJson gst)).setObjVal! TaxKernel.K.«ostcCents».name (toJson ostc)).setObjVal! TaxKernel.K.«ccbCents».name (toJson ccb)).setObjVal! TaxKernel.K.«ocbCents».name (toJson ocb)).setObjVal! TaxKernel.K.«benefitsCents».name (toJson cents)
    (j.setObjVal! TaxKernel.K.«benefits».name (toJson benefits)).setObjVal! TaxKernel.K.«detail».name d'

def withConditions (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => adjust c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withConditions d.base, years := d.years.map withConditions }

end CaGlobal.BenefitConditions
