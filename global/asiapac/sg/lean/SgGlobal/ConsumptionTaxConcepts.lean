import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Voluntary consumption-tax registration below the compulsory threshold

`company.consumptionTaxRegistered` records that the supplier is registered for the country's VAT/GST despite
turnover not requiring registration. `company.consumptionTaxThresholdTurnover` records the positive statutory
turnover base after aggregation and exclusions; absent or zero keeps the model's ordinary turnover. Only a family
covering VAT sees either adjustment; all other families see the original canonical record. Neutral values are
definitionally the original model path.

Shared R8 concept layer.  Country provisions and official URLs are recorded in
`loopholes/blockers/R8/FIXES.md` and `CONCEPT_KEYS.md`.
-/

namespace SgGlobal.ConsumptionTaxConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def registered (allowRegistration : Bool) (g : CanonGlobal) : Bool :=
  allowRegistration && TaxKernel.K.«consumptionTaxRegistered».bool (companyJ g)

def thresholdTurnover (g : CanonGlobal) : Int :=
  TaxKernel.K.«consumptionTaxThresholdTurnover».int (companyJ g)

/-- GST Act 1993 (Singapore) First Schedule para 1(1)(b), prospective view (IRAS, "Do I need to register for GST":
"Under the prospective view, expected to be more than $1 million in the next 12 months"). Input
`company.expectedTaxableTurnoverNext12m`: value of taxable supplies expected in the next 12 months.
Absent or 0 = prospective test not applied. -/
def expectedTurnover (g : CanonGlobal) : Int :=
  TaxKernel.K.«expectedTaxableTurnoverNext12m».int (companyJ g)

def prospective (threshold : Int) (g : CanonGlobal) : Bool :=
  g.entity == .company && expectedTurnover g > threshold

def active (allowRegistration : Bool) (g : CanonGlobal) : Bool :=
  g.entity == .company && (registered allowRegistration g || thresholdTurnover g > 0)

/-- The existing country VAT family tests its statutory compulsory-registration threshold against turnover. -/
def adjusted (threshold : Int) (allowRegistration : Bool) (g : CanonGlobal) : CanonGlobal :=
  let turnover :=
    if registered allowRegistration g then 1000000000000000
    else if prospective threshold g then 1000000000000000
    else if thresholdTurnover g > threshold then 1000000000000000 else 0
  { g with company := { g.company with turnover := turnover } }

def isConsumptionTax (f : Family) : Bool := f.covers.any (· == .vat)

def wrapFamily (threshold : Int) (allowRegistration : Bool) (f : Family) : Family :=
  if isConsumptionTax f then
    { f with run := fun args g previous =>
        if active allowRegistration g || prospective threshold g then f.run args (adjusted threshold allowRegistration g) previous else f.run args g previous }
  else f

def wrap (threshold : Int) (allowRegistration : Bool) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapFamily threshold allowRegistration) }

def dated (threshold : Int) (allowRegistration : Bool) (d : DatedModel) : DatedModel :=
  { base := wrap threshold allowRegistration d.base,
     years := d.years.map (wrap threshold allowRegistration) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard active true { id := "absent", household := { id := "absent" } } == false
#guard active true { id := "false", entity := .company, household := { id := "false" }, raw := json% {"company": {"consumptionTaxRegistered": false, "consumptionTaxThresholdTurnover": 0}} } == false
#guard active true { id := "registered", entity := .company, household := { id := "registered" }, raw := json% {"company": {"consumptionTaxRegistered": true}} } == true
#guard active false { id := "not-allowed", entity := .company, household := { id := "not-allowed" }, raw := json% {"company": {"consumptionTaxRegistered": true}} } == false
#guard active false { id := "base", entity := .company, household := { id := "base" }, raw := json% {"company": {"consumptionTaxThresholdTurnover": 1}} } == true

end SgGlobal.ConsumptionTaxConcepts

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard SgGlobal.ConsumptionTaxConcepts.prospective 1000000 { id := "p1", entity := .company, household := { id := "p1" }, raw := json% {"company": {"expectedTaxableTurnoverNext12m": 1000001}} } == true
#guard SgGlobal.ConsumptionTaxConcepts.prospective 1000000 { id := "p0", entity := .company, household := { id := "p0" }, raw := json% {"company": {"expectedTaxableTurnoverNext12m": 1000000}} } == false
