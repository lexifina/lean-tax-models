import TaxKernel.Global
import TaxKernel.Global2.MultiYear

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
    boolField (g.raw.getObjValD "company") "profitExcludesDividends"

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let total := g.company.profit + g.company.dividendsReceived
  let co := (g.raw.getObjValD "company").setObjVal! "profit" (toJson total)
  let co := co.setObjVal! "profitExcludesDividends" (toJson false)
  { g with company := { g.company with profit := total },
           raw := g.raw.setObjVal! "company" co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if active g && f.covers.contains .cit then
        let original := f.run args g previous
        let changed := f.run args (adjusted g) previous
        original.filter (fun c => c.oecd != .cit) ++
          (changed.filter (fun c => c.oecd == .cit)).map (fun c =>
            { c with statute := c.statute ++ "; Wet Vpb 1969 arts.7/13: explicitly separate dividend receipts included once before taxable-profit computation" })
      else f.run args g previous }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end NlGlobal.DividendAccounting
