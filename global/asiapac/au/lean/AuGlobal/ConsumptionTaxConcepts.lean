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

namespace AuGlobal.ConsumptionTaxConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def registered (allowRegistration : Bool) (g : CanonGlobal) : Bool :=
  allowRegistration && TaxKernel.K.«consumptionTaxRegistered».bool (companyJ g)

def thresholdTurnover (g : CanonGlobal) : Int :=
  TaxKernel.K.«consumptionTaxThresholdTurnover».int (companyJ g)

def active (allowRegistration : Bool) (g : CanonGlobal) : Bool :=
  g.entity == .company && (registered allowRegistration g || thresholdTurnover g > 0)

/-- The existing country VAT family tests its statutory compulsory-registration threshold against turnover. -/
def adjusted (threshold : Int) (allowRegistration : Bool) (g : CanonGlobal) : CanonGlobal :=
  let turnover :=
    if registered allowRegistration g then 1000000000000000
    -- f29 correction (2026-11-26): A New Tax System (Goods and Services Tax) Act 1999 s. 188-10 (1) (held
    -- asiapac/au/law/fedleg/gst_C94.txt): "You have a GST turnover that meets a particular turnover threshold if:
    -- (a) your current GST turnover is at or above the turnover threshold ...; or (b) your projected GST turnover is
    -- at or above the turnover threshold"; s. 23-5 requires registration when the GST turnover meets the threshold.
    -- The wrapper tested "above" (the reading of other countries' statutes); Australia's is "at or above".
    else if thresholdTurnover g ≥ threshold then 1000000000000000 else 0
  { g with company := { g.company with turnover := turnover } }

def isConsumptionTax (f : Family) : Bool := f.covers.any (· == .vat)

def wrapFamily (threshold : Int) (allowRegistration : Bool) (f : Family) : Family :=
  if isConsumptionTax f then
    { f with run := fun args g previous =>
        if active allowRegistration g then f.run args (adjusted threshold allowRegistration g) previous else f.run args g previous }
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

end AuGlobal.ConsumptionTaxConcepts
