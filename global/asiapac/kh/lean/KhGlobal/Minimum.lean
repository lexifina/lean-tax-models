import KhGlobal.Resource
import TaxKernel.Keys
import TaxKernel.KeyRead
import KhGlobal.FamilyIds

/-!
# Cambodia: ordinary company minimum tax, 2025 and 2026

National rule. Prakas 578/2024 arts 51,55,57,67 (effective 1 January 2025):
«អត្រា ១ (មួយ) ភាគរយ នៃផលរបរប្រចាំឆ្នាំ ... វៀរលែងតែអាករលើតម្លៃបន្ថែម»:
1% of annual turnover including non-VAT taxes. Prakas 638/2017 arts 5–7:
GDT accounting assessment determines proper/improper records; an assessment
is a fact, not inferred here from turnover, invoices or an audit threshold.
Prakas 578 art 51(2) exempts a QIP with an independent audit report.

company.turnover is the annual statutory turnover (whole KHR), zero by the
existing canon's default. company.accountingAssessment is the GDT assessment
applicable to this year: proper, improper, or unknown/absent. QIP status and
independentAuditReport are separate factual company booleans. Credit ordering
under art 55, fractional minimum amounts and other special regimes are not
computed here. See owners/KH/MINIMUM_CIT_LAW.md for sources, hashes, Khmer
conditions and the scope of the annual-liability output before cash payments.
-/

namespace KhGlobal.Minimum
open TaxKernel TaxKernel.Global Lean

def optionalBool (j : Json) (key : String) : Except String (Option Bool) :=
  match j.getObjVal? key with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.bool b) => .ok (some b)
  | _ => .error ("company." ++ key ++ " requires a boolean fact")

/-- Additional minimum tax after credit for ordinary income tax, art 57. -/
def additional (g : CanonGlobal) : Except String Int := do
  let co := g.company
  let j := Resource.companyJson g
  if co.turnover < 0 then throw "negative annual turnover is outside the input contract"
  if (Resource.number? j "foreignTaxCredit").getD 0 != 0 ||
      (Resource.number? j "advanceDividendTaxPaid").getD 0 != 0 ||
      ((TaxKernel.K.«incomes».arr g.raw).toList.any fun i =>
        TaxKernel.K.«foreign».bool i && TaxKernel.K.«withheld».int i != 0) then
    throw "article 55 foreign/dividend credit ordering is not modelled; ordinary income tax remains before those credits"
  let regular := Corporate.cit.citTax co
  -- No accounting classification can create additional tax in this range.
  if co.turnover ≤ regular * 100 then return 0
  let qip ← optionalBool j "qualifiedInvestmentProject"
  let audit ← optionalBool j "independentAuditReport"
  if qip == some true && audit == some true then return 0
  let assessment ← match j.getObjVal? TaxKernel.K.«accountingAssessment».name with
    | .error _ => pure "unknown"
    | .ok .null => pure "unknown"
    | .ok (.str s) => pure s
    | _ => throw "company.accountingAssessment requires the applicable GDT assessment"
  if assessment == "proper" then return 0
  if assessment != "improper" then
    throw "minimum tax may exceed ordinary tax: applicable GDT accountingAssessment (proper/improper) is missing or not recognised"
  if qip == some true && audit.isNone then
    throw "QIP minimum-tax exemption requires the independentAuditReport fact"
  if co.turnover % 100 != 0 then
    throw "fractional KHR minimum tax: a rounding rule has not been established"
  return pos (co.turnover / 100 - regular)

def statute : String :=
  "Prakas 578/2024 arts 51,55,57,67; Prakas 638/2017 arts 5–7; annual turnover includes non-VAT taxes; applicable GDT accounting assessment; before cash payments on account"

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id != some KhGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then f else
      { f with run := fun args g prev =>
        let prior := f.run args g prev
        if g.entity != .company || Resource.selected g then prior else
        match additional g with
        | .error _ => prior
        | .ok extra =>
          if extra == 0 then prior else
          prior ++ [charge .cit "Minimum tax" g.company.turnover id
            (fun _ => g.company.turnover / 100) (Corporate.cit.citTax g.company)
            (statute := statute)] },
    unsupported := fun args g =>
      let prior := m.unsupported args g
      if g.entity != .company || Resource.selected g then prior else
      let rest := prior.filter (· != Resource.oldScope)
      let rest := rest ++ (if prior.contains Resource.oldScope then
        ["small-taxpayer bands and other resource classes not modelled"] else [])
      match additional g with
      | .ok _ => rest
      | .error reason => rest ++ ["minimum tax not computed: " ++ reason] }

def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end KhGlobal.Minimum
