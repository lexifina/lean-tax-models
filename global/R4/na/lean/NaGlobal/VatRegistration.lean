import NaGlobal.Consumption
import NaGlobal.ConsumptionTaxConcepts
import NaGlobal.SupplyTaxConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.VatRegistration
open Lean TaxKernel TaxKernel.Global

inductive Status where
  | applies (basis : String)
  | notEffective (basis : String)
  | unresolved (basis : String)

def taxableTurnover (input : CanonGlobal) : Option Int := Id.run do
  let determined := ConsumptionTaxConcepts.thresholdTurnover input
  if determined > 0 then return some determined
  if input.company.turnover ≤ 0 then return none
  let sales := SupplyTaxConcepts.saleJs input
  let adjustment := isum (sales.map fun record =>
    let original := parseSupply record
    let taxable := SupplyTaxConcepts.classedSupply original record
    taxable.net - original.net)
  return some (pos (input.company.turnover + adjustment))

def status (input : CanonGlobal) : Status := Id.run do
  let company := ConsumptionTaxConcepts.companyJ input
  let timing := TaxKernel.K.«vatRegistrationPeriod».str company
  if timing == "beforeEffectiveDate" then return .notEffective "s. 16: supplies before registration took effect"
  if timing != "" then return .unresolved "s. 16: supply and credit periods require allocation at the effective date"
  if ConsumptionTaxConcepts.registered true input then return .applies "ss. 15-17: registration effective for these supplies"
  if ["namibianStatutoryRegionalCouncil", "namibianLocalAuthorityCouncil"].contains (TaxKernel.K.«vatAuthorityClass».str company) then
    return .applies "ss. 15(5), 16(4)(b): regional or local authority carrying on the reported taxable activity"
  let relief := TaxKernel.K.«vatCommissionerSoleExcessReason».str company
  if ["cessation", "substantialPermanentReduction", "replacementOfCapitalGoods"].contains relief then
    return .notEffective "s. 15(3): Commissioner satisfied the excess has solely the specified cause"
  if relief != "" then return .unresolved "s. 15(3): stated Commissioner determination not classified"
  if TaxKernel.K.«reasonablyExpectedTaxableSupplies12Months».int company > 1000000 then
    return .applies "s. 15(1)(b)(ii): taxable supplies reasonably expected to exceed N$1,000,000 in 12 months"
  match taxableTurnover input with
  | some amount =>
    if amount > 1000000 then return .applies "s. 15(1)(b)(i): taxable supplies exceeded N$1,000,000 in 12 months"
    return .notEffective "s. 15(1)(b): taxable supplies do not exceed N$1,000,000; no effective registration or higher reasonable forecast reported"
  | none => return .unresolved "s. 15: no effective registration or sufficient information about 12-month taxable supplies"

def supplierCharge (company : Company) (applies : Bool) (basis : String) : Charge :=
  let vat := NaGlobal.vatX
  let due := if applies then vat.outputTax company.sales - divR .down (vat.inputTax company.inputs * vat.proRataBp company.sales) BP else 0
  charge .vat vat.name (isum (company.sales.map (·.net))) id (fun _ => due) (eventTag := some .supplies) (bearer := .consumer)
    (statute := "Value-Added Tax Act 10/2000 s. 6(1), " ++ basis ++ "; Act 5/2024 s. 3; GN 281/2024")

def family (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam5111ValueAddedTax) then original else
    { original with run := fun args input previous =>
        let charges := original.run args input previous
        if input.entity != .company || input.company.sales.isEmpty then charges else
          charges.filterMap fun item =>
            if item.oecd != .vat || !item.isEvent .supplies then some item else
              match status input with
              | .applies basis => some (supplierCharge input.company true basis)
              | .notEffective basis => some (supplierCharge input.company false basis)
              | .unresolved _ => none }

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families.map family, unsupported := fun args input =>
      let previous := original.unsupported args input
      if input.entity != .company || input.company.sales.isEmpty then previous else
        match status input with
        | .unresolved basis => previous ++ ["5111 VAT on supplies: " ++ basis ++ "; not computed"]
        | _ => previous }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry => if (toString entry.year) == "2026" then model entry else entry }

end NaGlobal.VatRegistration
