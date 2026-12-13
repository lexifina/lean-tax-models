import MuGlobal.ChargeIds
import R4Common
import TaxKernel.WellFormed

/-!
# Mauritius 2025: income tax on companies (1200) and withholding

Source: Income Tax Act 1995, MRA consolidation (`world/B09-southern-africa/mu/law/ITAConsolidated.txt`).

* First Schedule Part IV: "Rate of income tax 15 per cent" (companies; Part II 3 % and Part III 5 % on the first
  1.5 billion rupees are for the activities listed in s. 44A-type provisions, not the default).
* Fourth Schedule (withholding): "1. Interest 10 per cent; 2. Royalties – (a) a resident 10 per cent (b) a
  non-resident 15 per cent"; payments to service providers 3 % (residents only); dividends are exempt income, no
  withholding.
-/

namespace MuGlobal
open TaxKernel TaxKernel.Global

def it : CorpRegime := { name := "Income tax (companies)", sched := Schedule.flat 1500 }

-- provenance: property (well-formedness of the parameter record)
theorem it_valid : TaxKernel.Global.CorpRegime.wf it = true := by decide

def wht : Wht :=
  { name := "Tax deduction at source",
    rules := [{ kind := .interest, rateBp := 1500, statute := "ITA s. 111B (a), 111C (1), (4), Sixth Schedule item 1 (15 %; MRA consolidation up to Finance Act 2026)", chargeId := some MuGlobal.ChargeIds.TdsInterest },
              { kind := .royalty, rateBp := 1500, statute := "ITA s. 111B (b), 111C (4), Sixth Schedule item 2 (b) (15 %, non-resident)", chargeId := some MuGlobal.ChargeIds.TdsRoyalty },
              { kind := .services, rateBp := 1000, statute := "ITA s. 111B (h) (payments by a person other than an individual to a non-resident for services rendered in Mauritius), Sixth Schedule item 8 (10 %)", chargeId := some MuGlobal.ChargeIds.TdsServices },
              { WhtRule.zero .dividend "ITA Second Schedule Part II Sub-Part B item 1 (a): dividends paid by a company resident in Mauritius are exempt income; no withholding" with chargeId := some MuGlobal.ChargeIds.TdsDividendZero }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def corporate : Family := R4.corpFamily "income tax (companies)" it {} "ITA First Schedule Part IV (15 %)" wht

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["Corporate Climate Responsibility Levy and the Fair Share Contribution on companies (Finance Acts 2024-2025): not modelled",
   "ITA First Schedule Parts II-III reduced rates (3 % / 5 %) for listed activities: not applied",
   "withholding (thirteenth pass): interest 15 % as printed in Sixth Schedule item 1 of the consolidation up to FA 2026 (the earlier 10 % of FA 2010 / FA 2012 is superseded; the amending note for 15 % was not located: flag); services 10 % apply to services rendered in Mauritius only (s. 111B (h))"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax it {} { profit := 1000000 } == 150000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0
-- provenance: property (L057 D18: every withholding rule carries its typed id)
#guard wht.rules.all (·.chargeId.isSome)

end MuGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/ITAConsolidated_20261211.txt: "FIRST SCHEDULE ... PART III ... (a) first 1.5 billion rupees 5 per cent b) remainder 15 per cent PART IV Rate of income tax 15 per cent", quoted): 15 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 150,000 / 1,500,000
#guard MuGlobal.it.citTax { profit := 1000000, turnover := 0 } == 150000
#guard MuGlobal.it.citTax { profit := 10000000, turnover := 0 } == 1500000
-- B3 statute tests: end
