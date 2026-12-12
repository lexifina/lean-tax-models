import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Dividend accounting input convention

Netherlands, national rule, 2025 and 2026. Wet Vpb 1969 art.7(2):
"Het belastbare bedrag is de in een jaar genoten belastbare winst verminderd met
 de op de voet van Hoofdstuk IV te verrekenen verliezen." Article13(1):
"Bij het bepalen van de winst blijven buiten aanmerking de voordelen uit hoofde
 van een deelneming"; article13(2)(a): "ten minste 5%".
Held official versions (operative text read before this change):
https://wetten.overheid.nl/BWBR0002672/2025-07-01
SHA256 433bd19127d7a96c084efff48c732149c5963963414e9f35d7dd0e8a191de713
https://wetten.overheid.nl/BWBR0002672/2026-01-01
SHA256 4a0c8998a8c92985c66ebb5f2f9c34d463f7569e213daaaa44f5f26bb131f18b

company.profit normally includes dividendsReceived. The explicit input flag
profitExcludesDividends declares the alternative accounting presentation: profit
before these receipts. Add them once before existing CIT rules determine taxable
profit. Existing participation eligibility and payer-deduction conditions still
apply in their own layers; this flag grants no exemption. No tax rate changes.
-/
namespace NlGlobal.DividendAccounting
open TaxKernel TaxKernel.Global Lean

def active (g : CanonGlobal) : Bool :=
  g.entity == .company && (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«profitExcludesDividends».bool (g.raw.getObjValD TaxKernel.K.«company».name)

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let total := g.company.profit + g.company.dividendsReceived
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«profit».name (toJson total)
  let co := co.setObjVal! TaxKernel.K.«profitExcludesDividends».name (toJson false)
  { g with company := { g.company with profit := total },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

/-- Wet Vpb 1969 arts.7/13: normalize the declared accounting presentation before
all charge families and the ledger gross/net totals read the same canonical input. -/
def normalizeLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
      match parseGlobal j with
      | .error _ => line
      | .ok g => if active g then (adjusted g).raw.compress else line

end NlGlobal.DividendAccounting
