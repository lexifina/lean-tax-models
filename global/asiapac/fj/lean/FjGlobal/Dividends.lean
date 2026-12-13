import FjGlobal.MF
import FjGlobal.ChargeIds

/-!
# Fiji company dividends, 2025 and 2026

Exempt Income Regulations Schedule Part5(1), original English:
"Any dividend received is exempt income." No domestic-payer restriction.
Official Schedule read 26 November 2026:
https://www.laws.gov.fj/api/retrieve_html/LOF_LOF.VOL9.SGM_LOF.CAP201.IERFJ16.SCH
SHA256 ab9273b9423f0b00c89e078ea29d1730a826fdb77b65a77874d1b205e2775745.
Held FRCS compilation revised 1 August 2025 corroborates Part5(1):
https://frcs.org.fj/files/2026/06/INCOME-TAX-ACT-2015-Revised-to-1-August-2025.pdf
SHA256 87855fedb8d9b58c8b4a64a25d40ba48fc1f7f4fd6a2335fd2c1b7378d3bf4c4.
Later LN12/2025 and LN60/2026 read; neither changes this provision.

The canonical total dividendsReceived is included in accounts profit. Remove
it once and clear the dividend field before the existing domestic MF reader.
No shareholding threshold, holding period or new confirmation input is added.
Capital disposal gains, non-dividend profits and withholding retain their rules.
Foreign credits or refunds are not calculated by this income-exclusion reader.
-/

namespace FjGlobal.Dividends
open TaxKernel TaxKernel.Global

def wrapFamily (f : Family) : Family :=
  if !f.covers.any (· == .cit) then f else
  { f with run := fun args g prior =>
      let amount := pos g.company.dividendsReceived
      if g.entity != .company || amount == 0 then f.run args g prior else
      let g' := { g with company := { g.company with
        profit := g.company.profit - amount, dividendsReceived := 0 } }
      (f.run args g' prior).map fun c =>
        if c.isId FjGlobal.ChargeIds.IncomeTaxOnCompanies then
          { c with statute := c.statute ++ "; Exempt Income Schedule Part5(1): any dividend received is exempt, including foreign dividends; 2025 and 2026" }
        else c }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end FjGlobal.Dividends
