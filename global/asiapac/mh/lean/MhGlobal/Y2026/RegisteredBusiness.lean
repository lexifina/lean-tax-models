import MhGlobal.Y2026.FinancialVat
import MhGlobal.FoodEntry
import MhGlobal.Y2026.Corporate
import MhGlobal.G2Company5
import TaxKernel.Keys
import TaxKernel.KeyRead
import MhGlobal.ChargeIds

namespace MhGlobal.Y2026.RegisteredBusiness
open Lean TaxKernel TaxKernel.Global

def detail (g : CanonGlobal) := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null

def smallRegistered (g : CanonGlobal) : Bool :=
  g.entity == .company &&
  g.company.turnover < G2Vat2.vat26_1.threshold && TaxKernel.K.«consumptionTaxRegistered».bool (detail g)

def incomeActive (g : CanonGlobal) := smallRegistered g && eventDate g ≥ "2026-10-01"

def vatActive (g : CanonGlobal) := smallRegistered g &&
  ((g.str? "date").bind (dayOfYear? g.year)).all (fun day => G2Vat2.dv26.periodAt g.year day != 0)

def registeredPeriod (period : VatPeriod) : VatPeriod :=
  { period with
    vat := { period.vat with threshold := -1 }
    statute := period.statute ++ "; effective consumption tax registration (48 MIRC ch. 9 §§7, 913–914)" }

def registeredPeriods : DatedVat :=
  { G2Vat2.dv26 with periods := G2Vat2.dv26.periods.map registeredPeriod }

def allocatedSupplies (company : Company) (entries : List Charge) : List Charge := Id.run do
  let vat := G2Vat2.vat26_1
  let supplies := fun (entry : Charge) => entry.tax == vat.name && entry.isEvent .supplies
  if company.inputs.isEmpty || !entries.any supplies ||
      (company.sales ++ company.inputs).any (fun item => item.net < 0) then return entries
  let total := isum (company.sales.map (·.net))
  let taxable := isum ((company.sales.filter (fun item => item.exported || vat.classOf item.good != .exempt)).map (·.net))
  if taxable ≤ 0 || taxable ≥ total then return entries
  let credit := divR .down (vat.inputTax company.inputs * taxable) total
  let net := vat.outputTax company.sales - credit
  return entries.map fun entry => if supplies entry && entry.due != net then
    { entry with gross := net, due := net, statute := entry.statute ++ "; 48 MIRC ch. 9 §930(2): shared input tax apportioned by the value of taxable supplies over total supplies for the CT period" }
    else entry

def vatRun (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge := Id.run do
  let classified := FinancialVat.classified g
  let view := G2Vat2.vatInput classified
  let small := vatActive g
  let entries := if small then
    (G2Vat2.dv26.basketCharges view ++ registeredPeriods.businessCharges view).filter (·.tax != G2Vat2.vat26_0.name)
    else G2Vat2.family26.run args classified prior
  if g.entity != .company || g.company.turnover < 0 || (!small && g.company.turnover < G2Vat2.vat26_1.threshold) then return entries
  return allocatedSupplies view.company entries

def excessNotice (g : CanonGlobal) (entry : Charge) : Option String := do
  if entry.tax != G2Vat2.vat26_1.name || !entry.isEvent .supplies || entry.due ≥ 0 then none else
    if (g.company.sales ++ g.company.inputs).any (fun line => line.net < 0) then
      some "Consumption tax (§§934–938): signed supply amounts do not establish a credit note, period of adjustment or refund. No negative tax payment computed."
    else
      some s!"Consumption tax (§§937–938): projected excess input credit USD {-entry.due} on the represented supplies and inputs. Ordinary excess carries forward; credit history, regular-excess status and refund payment are not determined."

def payable (g : CanonGlobal) (entry : Charge) : Charge :=
  if (excessNotice g entry).isSome then
    { entry with gross := 0, due := 0, statute := entry.statute ++ "; 48 MIRC ch. 9 §§937–938: negative ledger result is not a refund payment" }
  else entry

def vatFamily : Family :=
  { FinancialVat.family26 with run := fun args g prior => (vatRun args g prior).map (payable g) ++ FoodEntry.borderCharges g }

def classificationNotes (g : CanonGlobal) :=
  OccupancyVat.scopeNotes g <| if vatActive g then G2Vat2.notes26 { g with company := { g.company with sales := [] } } ++
    (if g.company.sales.isEmpty then [] else ["Consumption tax: effective registration supplied; ordinary taxable sales, documented zero-rated exports and identified exempt supplies use their respective classes. Registration eligibility and additional exemptions are not inferred."])
  else G2Vat2.notes26 g

def vatNotes (g : CanonGlobal) :=
  classificationNotes g ++ (if g.entity == .company && !g.company.sales.isEmpty &&
      (g.company.inputs.any (fun line => line.net > 0) || g.company.sales.any (fun line => line.net < 0)) then
    (vatRun [] g []).filterMap (excessNotice g) else [])

def unresolvedGrossBand (g : CanonGlobal) : Bool :=
  g.entity == .company && eventDate g ≥ "2026-10-01" &&
  10000 < g.company.turnover && g.company.turnover < 300000 &&
  !TaxKernel.K.«consumptionTaxRegistered».bool (detail g)

def grossFamilies := Corporate.families.map fun family =>
  { family with run := fun args g prior =>
      if incomeActive g then Corporate.wht26.charges g.company
      else if unresolvedGrossBand g then
        (family.run args g prior).filter ((!·.isId MhGlobal.ChargeIds.GrossRevenueTaxNetProfitTaxAct20256))
      else family.run args g prior }

def residentLevies := G2Company5.levies26_1.map fun levy =>
  { levy with minTurnover := -1, statute := "48 MIRC ch. 7 §§704, 705(1)–(3), 706(1)(a)(ii), 709, 749(2): resident business; effective consumption tax registration excludes the small-business gross revenue tax; 16% on taxable income" }

def recordedProfit (g : CanonGlobal) : Bool :=
  ((detail g).getObjVal? TaxKernel.K.«profit».name).toOption.any (fun value => value.getNum?.isOk)

def missingLargeProfit (g : CanonGlobal) : Bool :=
  g.entity == .company && decide (eventDate g ≥ "2026-10-01") &&
    decide (g.company.turnover ≥ 300000) && !recordedProfit g

def ordinaryResident (g : CanonGlobal) : Bool := TaxKernel.K.«resident».bool (detail g)

def profitRun (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if incomeActive g then
    if ordinaryResident g && recordedProfit g then G2Company5.leviesOf residentLevies g else []
  else if missingLargeProfit g then []
  else G2Company5.family26.run args g prior

def shareholderProfitRun (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if g.entity == .company && decide (eventDate g ≥ "2026-10-01") && decide (0 < g.company.dividendsReceived) then
    let income := g.company.exemptIncome + g.company.dividendsReceived
    let view := { g with company := { g.company with exemptIncome := income } }
    (profitRun args view prior).map fun entry =>
      { entry with statute := entry.statute ++ "; 48 MIRC ch. 7 §§702(r)(1), 710(2)(a), 711(1)(a): dividend received as a shareholder excluded from taxable profit" }
  else profitRun args g prior

def profitFamily : Family := { G2Company5.family26 with run := shareholderProfitRun }

def profitNotes (g : CanonGlobal) : List String :=
  if unresolvedGrossBand g then G2Company5.notes26 g ++
    ["Gross revenue tax, 48 MIRC ch. 7 §706(1)(a),(3)–(4): the printed threshold in subsection (4) conflicts with its 3% base. No ordinary gross-revenue amount computed for this band; not an exemption. Separate international airline carriage, if applicable, requires its own receipts under §706(5),(8)."]
  else if missingLargeProfit g then G2Company5.notes26 g ++
    ["Net profit tax (48 MIRC ch. 7 §§705, 709): no numeric annual accounting profit supplied; turnover and adjustments alone do not establish taxable income. Tax not computed, not an exemption."]
  else if !incomeActive g then G2Company5.notes26 g
  else if !ordinaryResident g then ["Business income (§§704–706): effective consumption tax registration excludes §706(1)(a). Residence and source-specific taxable income or the separate nonresident international airline carriage base are not established; business tax not computed."]
  else if !recordedProfit g then ["Net profit tax (§§705, 709): resident registered business has no reported profit amount; tax not computed."]
  else G2Company5.notesOf residentLevies g

end MhGlobal.Y2026.RegisteredBusiness
