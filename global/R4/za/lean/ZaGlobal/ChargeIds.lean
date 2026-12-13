import TaxKernel.Global.Master

/-!
# ZaGlobal.ChargeIds (L057, reviewer D18 2026-12-13)

The typed identities of the charges the `Periods.headings` and `Periods.gains` family selectors pick. The rule that
makes the charge sets it; the selector tests `c.isId`, never the text of `c.tax`, which stays the printed label.
Never printed.
-/

namespace ZaGlobal.ChargeIds
open TaxKernel.Global

/-- dividends tax on dividends received by individuals (`Capital.divTax`; ITA s. 64E (1)) -/
def DivIndiv : ChargeId := ⟨"ZaGlobal.DivIndiv"⟩
/-- dividends tax, resident trust beneficial owner (`DividendRecipients.trustTax`; ITA ss. 64D, 64E (1)) -/
def DivTrust : ChargeId := ⟨"ZaGlobal.DivTrust"⟩
/-- dividends tax, foreign company share listed in the Republic (`DividendRecipients.listedForeignTax`; ITA s. 64D) -/
def DivForeignListed : ChargeId := ⟨"ZaGlobal.DivForeignListed"⟩
/-- dividends tax on employee share-trust dividends before 1 March 2017 (`Cover.extra`; ITA s. 64E) -/
def DwtPre2017 : ChargeId := ⟨"ZaGlobal.DwtPre2017"⟩
/-- the rules of `Corporate.whtR` (printed "Dividends tax") -/
def DwtDividend : ChargeId := ⟨"ZaGlobal.DwtDividend"⟩
def DwtInterest : ChargeId := ⟨"ZaGlobal.DwtInterest"⟩
def DwtRoyalty : ChargeId := ⟨"ZaGlobal.DwtRoyalty"⟩
def DwtServicesZero : ChargeId := ⟨"ZaGlobal.DwtServicesZero"⟩
/-- every charge printed with a tax starting "Dividends tax", with the kernel's unread placeholder -/
def DividendsTaxFamily : List ChargeId :=
  [DivIndiv, DivTrust, DivForeignListed, DwtPre2017, DwtDividend, DwtInterest, DwtRoyalty, DwtServicesZero, noWhtRuleId]
/-- capital gains tax stacked on the income tax (`Stack.zaCgt`, `Y2026.Capital.zaCgt26`; ITA s. 26A) -/
def CapitalGainsTax : ChargeId := ⟨"ZaGlobal.CapitalGainsTax"⟩
/-- City of Cape Town ordinary municipal property rates (`MunicipalProperty.charges`) -/
def CapeTownRates : ChargeId := ⟨"ZaGlobal.CapeTownRates"⟩

end ZaGlobal.ChargeIds
