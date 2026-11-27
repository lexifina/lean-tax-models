import R4Common

/-! # MU 2025: Other (P3-P7; generated from specs/pkgs/mu.json)

Fair share contribution on companies (5 % of chargeable income where supplies and chargeable income exceed Rs 24 million) (Value Added Tax Act Part XC s. 53M-53N, inserted by the Finance (Miscellaneous Provisions) Act 2025): s. 53N (1): 'every company having (a) supplies exceeding 24 million rupees in an accounting year or is required to be registered under this Act; and (b) chargeable income exceeding 24 million rupees in an accounting year, shall be liable to pay ... a fair share contribution'; (2): 'in the case of a company other than a bank ... (a) 5 per cent of its chargeable income, where it is subject to income tax at the rate specified under Part IV of the First Schedule ... (b) 2 per cent ... under Part II'; (5): not reduced by any income tax credit. -/

namespace MuGlobal
open TaxKernel TaxKernel.Global

def fsc : Family :=
  -- VAT Act ss. 53N(8), 53P(7): income from 1 July 2025; calendar 2025, 12 months of income: 5% on 6/12 of income.
  R4.profitLevyFamily .cit "Fair share contribution on companies (5 % of chargeable income where supplies and chargeable income exceed Rs 24 million)" 250 "VAT Act ss. 53N(1), (2), (8), 53P(6)-(7), Finance Act 2025: 5% on income apportioned to 1 July-31 December for a calendar 2025 accounting year with 12 months of gross income; equivalent to 2.5% of annual chargeable income; eligibility uses annual income and supplies" (24000000) (24000000)

def fscT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 30000000, profit := 25000000 } }
#guard ((fsc.run [] fscT0 []).map (·.due)) == [625000]
def fscT1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 30000000, profit := 24000000 } }
#guard ((fsc.run [] fscT1 []).map (·.due)) == []
def fscT2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 20000000, profit := 30000000 } }
#guard ((fsc.run [] fscT2 []).map (·.due)) == []
#guard ((fsc.run [] { id := "h", household := { id := "h" } } []).map (·.due)) == []

def otherNotes (g : CanonGlobal) : List String :=
  []

end MuGlobal
