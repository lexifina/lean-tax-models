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
Interest records use their nonnegative net amount, including negative adjustments
already present in annual PIT. ELSTER2025 Anlage KAP Zeile26: repaid interest
"in Zeile 18 als negativen Betrag"; EStG §20(1)Nr7 and §20(9), both-year sources,
versions/hashes/conditions: owners/DE/NET_INTEREST27_LAW_READY.json.
Negative net interest, dividend/rent records, household aggregates and disposal
losses retain their previous context; no new loss-bucket or carryforward rule. -/
def assessmentHousehold (g : CanonGlobal) : HouseholdLine :=
  let c := g.household
  let interest := IncomeRecords.recordAmount g .interest
  let otherKinds : List IncomeKind := [.dividend, .rent]
  if interest < 0 || (g.incomes.any (fun i => otherKinds.contains i.kind && i.amount < 0)) ||
    c.interest < 0 || c.dividends < 0 || c.capitalGains < 0 || c.rentalIncome < 0 ||
    g.disposals.any (fun d => d.gain < 0) then c else
  addToRaw c { interest := interest,
               dividends := IncomeRecords.recordAmount g .dividend,
               rentalIncome := IncomeRecords.recordAmount g .rent }

/-- Subtract the exact assessment decimals before the existing whole-unit
ledger conversion. Retain the previous computation if decimal fields are absent. -/
def stacked (pit : HouseholdLine → Json) (c : HouseholdLine) (add : HouseholdAdd) : Int :=
  let full := pit (addToRaw c add)
  let baseline := pit c
  (IncomeRecords.preciseDifference full baseline).getD
    (jsonIncomeTax full - jsonIncomeTax baseline)

end DeGlobal.GainPrecision
