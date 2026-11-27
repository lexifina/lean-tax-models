import R4Common
import TaxKernel.Global2.Valuation

/-! # ZA 2025: Transfers (P3-P7; generated from specs/pkgs/za.json)

Estate duty (20 % of the dutiable value to R30 million, 25 % above; R3,5 million abatement; spouse and PBO deductions), on the estate (Estate Duty Act 45 of 1955 s. 2, 4 (h), 4 (q), 4A; SARS 'Estate Duty' page (fetched 2026-11-21). Liability: the deceased estate (executor). Declared reading: the entity's inheritances are the legacies of ONE estate; one charge (event 'estate') on their sum less legacies to the spouse and to charities, after the abatement (kernel estateCharge)): SARS 'Estate Duty' page (facts, paraphrased): dutiable value = net value of the estate less a R3,5 million abatement; duty 20 % up to R30 million of dutiable value, 25 % above; paid by the executor. Property passing to the surviving spouse (s. 4 (q)) and bequests to public benefit organisations (s. 4 (h)) are deductible. one charge on the estate instead of a charge on each inheritance received.

Donations tax (20 % of donations to R30 million aggregated since 1 March 2018, 25 % above; first R150 000 a year exempt; spouses and PBOs exempt), on the donor (Income Tax Act 58 of 1962 s. 54, 56 (1) (b), (h), 56 (2) (b), 59, 64 (1); SARS 'Donations Tax' page (fetched 2026-11-21). Liability: the donor (s. 59). Declared reading: each gift record is read from the donor's side (event 'gift i'), the donor's only gift of the year, on top of the record's 'prior' gifts made within 7 years (since 1 March 2018)): SARS 'Donations Tax' page (facts, paraphrased): since 1 March 2018, 20 % on donations up to R30 million in aggregate and 25 % on the excess (s. 64 (1)); the aggregate is counted net of exemptions (s. 56); a natural person's first R150 000 of donations in a year of assessment is exempt (s. 56 (2) (b)); gifts to a spouse or to an approved public benefit organisation are exempt (s. 56 (1)). the donor's tax on the gift (aggregation through 'prior') instead of a tax on each gift received. -/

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
  marketValued <| R4.donorGiftFamily "Donations tax (20 % of donations to R30 million aggregated since 1 March 2018, 25 % above; first R100 000 a year exempt; spouses and PBOs exempt), on the donor" [(30000000, 2000)] 2500 100000 [.spouse, .charity] 7 "Income Tax Act 58 of 1962 ss. 54, 56 (1) (b), (h), 56 (2) (b), 59, 64 (1); Act 8 of 2007, Appendix I Part II (natural-person exemption R100 000 per assessment year). Liability: the donor (s. 59). Declared reading: each gift record is read from the donor's side (event 'gift i'), the donor's only gift of the year, on top of the record's 'prior' gifts made within 7 years (since 1 March 2018)"

def donationsTaxT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 999, relation := .child }, { kind := .gift, value := 1150000, relation := .child, prior := [(29500000, 1), (123456789, 8)] }, { kind := .gift, value := 1150000, relation := .unrelated, prior := [(0, 1), (123456789, 8)] }, { kind := .gift, value := 1150000, relation := .spouse, prior := [(0, 1), (123456789, 8)] }] }
#guard ((donationsTax.run [] donationsTaxT []).map (·.due)) == [237500, 210000, 0]

def transfersNotes (g : CanonGlobal) : List String :=
  []

end ZaGlobal
