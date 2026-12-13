import TaxKernel.Global.Master

/-!
# MuGlobal.ChargeIds (L057, reviewer D18 2026-12-13)

The typed identities of the charges the `Periods.headings` family selectors pick. The rule that makes the charge sets
it; the selector tests `c.isId`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MuGlobal.ChargeIds
open TaxKernel.Global

/-- tax deduction at source on interest (ITA s. 111B (a)) -/
def TdsInterest : ChargeId := ⟨"MuGlobal.TdsInterest"⟩
/-- tax deduction at source on royalties (ITA s. 111B (b)) -/
def TdsRoyalty : ChargeId := ⟨"MuGlobal.TdsRoyalty"⟩
/-- tax deduction at source on services (ITA s. 111B (h)) -/
def TdsServices : ChargeId := ⟨"MuGlobal.TdsServices"⟩
/-- the cited zero on dividends (ITA Second Schedule Part II Sub-Part B item 1 (a)) -/
def TdsDividendZero : ChargeId := ⟨"MuGlobal.TdsDividendZero"⟩
/-- every charge of `MuGlobal.wht` ("Tax deduction at source"), with the kernel's unread placeholder -/
def TdsFamily : List ChargeId := [TdsInterest, TdsRoyalty, TdsServices, TdsDividendZero, noWhtRuleId]
/-- Contribution Sociale Généralisée, employer (`Social.csg`) -/
def CsgEmployer : ChargeId := ⟨"MuGlobal.CsgEmployer"⟩
/-- Portable Retirement Gratuity Fund, employer contribution (`Social.prgf`) -/
def PrgfEmployer : ChargeId := ⟨"MuGlobal.PrgfEmployer"⟩

end MuGlobal.ChargeIds
