import R4Common
import TaxKernel.Global2.Valuation

/-! # ZA 2025: Transfers (P3-P7; generated from specs/pkgs/za.json)

Estate duty (20 % of the dutiable value to R30 million, 25 % above; R3,5 million abatement; spouse and PBO deductions), on the estate (Estate Duty Act 45 of 1955 s. 2, 4 (h), 4 (q), 4A; SARS 'Estate Duty' page (fetched 2026-11-21). Liability: the deceased estate (executor). Declared reading: the entity's inheritances are the legacies of ONE estate; one charge (event 'estate') on their sum less legacies to the spouse and to charities, after the abatement (kernel estateCharge)): SARS 'Estate Duty' page (facts, paraphrased): dutiable value = net value of the estate less a R3,5 million abatement; duty 20 % up to R30 million of dutiable value, 25 % above; paid by the executor. Property passing to the surviving spouse (s. 4 (q)) and bequests to public benefit organisations (s. 4 (h)) are deductible. one charge on the estate instead of a charge on each inheritance received.

Donations tax is charged to the donor (Income Tax Act 58 of 1962 ss. 54, 59). Gift records for one assessment year
are grouped by donor (`person`), with the annual exemption shared across that donor's non-exempt gifts (s. 56).
Each gift increases the taxable aggregate for the rates in s. 64 (1), on top of prior taxable gifts supplied outside
the current case. -/

namespace ZaGlobal
open TaxKernel TaxKernel.Global

/-- Estate Duty Act 1955 s. 5 (1) (property valued at its fair market value at the date of death) and Income Tax Act
1962 s. 62 (1) (a) (donations valued at fair market value): the family reads the market value of each transfer (`value`;
an `assessed` key is not the statute's value; kernel 2.19.0 `Transfer.atBasis .market`). -/
def marketValued (f : Family) : Family :=
  { f with run := fun a g p => f.run a { g with transfers := g.transfers.map (Transfer.atBasis .market) } p }

def estateDuty : Family :=
  marketValued <| R4.estateWholeFamily "Estate duty (20 % of the dutiable value to R30 million, 25 % above; R3,5 million abatement; spouse and PBO deductions), on the estate" [(30000000, 2000)] 2500 3500000 [.spouse, .charity] "Estate Duty Act 45 of 1955 s. 2, 4 (h), 4 (q), 4A; SARS 'Estate Duty' page (fetched 2026-11-21). Liability: the deceased estate (executor). Declared reading: the entity's inheritances are the legacies of ONE estate; one charge (event 'estate') on their sum less legacies to the spouse and to charities, after the abatement (kernel estateCharge)"

def estateDutyT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 20000000, relation := .child }, { kind := .inheritance, value := 20000000, relation := .sibling }, { kind := .inheritance, value := 20000000, relation := .spouse }, { kind := .gift, value := 999, relation := .child }] }
#guard ((estateDuty.run [] estateDutyT []).map (·.due)) == [7625000]

/-- Income Tax Act s. 56 (2) (b): for a natural-person donor the total exempt value "does not during any year of
assessment exceed R100 000" (Act 8 of 2007, Appendix I Part II). Both calendar keys retain this amount pending an
enacted amendment. Bill B34-2026 clause 9 proposes a change, but was still at Introduction on 27 November 2026. -/
def donationsTax : Family :=
  let name := "Donations tax (20 % of donations to R30 million aggregated since 1 March 2018, 25 % above; first R100 000 a year exempt; spouses and PBOs exempt), on the donor"
  let statute := "Income Tax Act 58 of 1962 ss. 54, 56 (1) (b), (h), 56 (2) (b), 59, 64 (1); Act 8 of 2007, Appendix I Part II. The donor shares one R100 000 exemption across the assessment year's gifts. The prior input is taxable history not included in those gifts."
  let annualExempt : Int := 100000 -- s. 56 (2) (b): "sum of the values of all property disposed of under donations"
  let duty := fun taxable => divR .down (R4.bandTicks [(30000000, 2000)] 2500 0 taxable) BP -- s. 64 (1)
  marketValued {
    name := s!"4300 {name}", covers := [.estate]
    run := fun _ global _ =>
      let gifts := global.transfers.zipIdx.filter (fun (transfer, _) => transfer.kind == .gift)
      let (_, charges) := gifts.foldl (fun (state : List (Nat × Int) × List Charge) (transfer, idx) =>
        let (values, charges) := state
        let earlierValue := ((values.find? (·.1 == transfer.person)).map (·.2)).getD 0
        let exempt := [Relation.spouse, .charity].contains transfer.relation
        let value := transfer.statutoryValue
        let nextValues := if exempt then values else
          (transfer.person, earlierValue + pos value) :: values.filter (·.1 != transfer.person)
        let priorTaxable := pos (R4.priorWithin transfer 7) + pos (earlierValue - annualExempt)
        let giftCharge := charge .estate name value
          (fun gross => if exempt then 0 else pos (gross - pos (annualExempt - earlierValue)))
          (fun taxable => duty (priorTaxable + taxable) - duty priorTaxable)
          (event := s!"gift {idx + 1}") (statute := statute)
        (nextValues, giftCharge :: charges)) ([], [])
      charges.reverse }

def donationsTaxT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 999, relation := .child }, { kind := .gift, value := 1150000, relation := .child, prior := [(29500000, 1), (123456789, 8)] }, { kind := .gift, value := 1150000, relation := .unrelated, person := 1, prior := [(0, 1), (123456789, 8)] }, { kind := .gift, value := 1150000, relation := .spouse, prior := [(0, 1), (123456789, 8)] }] }
#guard ((donationsTax.run [] donationsTaxT []).map (·.due)) == [237500, 210000, 0]
#guard ((donationsTax.run [] { donationsTaxT with transfers :=
  [{ kind := .gift, value := 60000, relation := .unrelated },
   { kind := .gift, value := 100000, relation := .spouse },
   { kind := .gift, value := 60000, relation := .unrelated }] } []).map (·.due)) == [0, 0, 4000]

def transfersNotes (g : CanonGlobal) : List String :=
  []

end ZaGlobal
