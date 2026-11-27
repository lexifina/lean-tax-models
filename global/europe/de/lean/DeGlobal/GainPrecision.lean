import DeGlobal.IncomeRecords

/-!
Exact decimal increment from the unchanged annual income assessment.
EStG §20(4): "Unterschied zwischen den Einnahmen aus der Veräußerung nach
Abzug der Aufwendungen ... und den Anschaffungskosten"; §23(3) similarly
defines the private-sale gain. The existing year-specific assessment supplies
the tax, including its existing classification, allowances and elections.
Official sources, versions, hashes and conditions: owners/DE/GAIN_PRECISION27_LAW_READY.json.
No rate, threshold, eligibility or statutory rounding rule is introduced.
Both the 2025 and separate 2026 gains modules call this helper.
-/
namespace DeGlobal.GainPrecision
open TaxKernel TaxKernel.Global Lean

/-- Use the same positive income-record context already present in annual PIT.
EStG §20(9): "Bei der Ermittlung der Einkünfte aus Kapitalvermögen" one
Sparer-Pauschbetrag; §2(1), §21(1) supply the other existing income context.
2025 annual ELSTER instructions and 2026 official consolidated text, quotes,
hashes and scope: owners/DE/RECORD_GAIN27_LAW_READY.json.
Negative-income/loss interactions retain their previous computation pending
separate source review; this guard is a coverage limit, not an exemption. -/
def assessmentHousehold (g : CanonGlobal) : Canon :=
  let c := g.household
  let ks : List IncomeKind := [.interest, .dividend, .rent]
  if (g.incomes.any (fun i => ks.contains i.kind && i.amount < 0)) ||
    c.interest < 0 || c.dividends < 0 || c.capitalGains < 0 || c.rentalIncome < 0 ||
    g.disposals.any (fun d => d.gain < 0) then c else
  addToRaw c { interest := IncomeRecords.recordAmount g .interest,
               dividends := IncomeRecords.recordAmount g .dividend,
               rentalIncome := IncomeRecords.recordAmount g .rent }

/-- Subtract the exact assessment decimals before the existing whole-unit
ledger conversion. Retain the previous computation if decimal fields are absent. -/
def stacked (pit : Canon → Json) (c : Canon) (add : HouseholdAdd) : Int :=
  let full := pit (addToRaw c add)
  let baseline := pit c
  (IncomeRecords.preciseDifference full baseline).getD
    (jsonIncomeTax full - jsonIncomeTax baseline)

end DeGlobal.GainPrecision
