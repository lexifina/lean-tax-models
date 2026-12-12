import TaxKernel.Global2

/-!
Fiji stamp duties framework and saved instruments, both 2025 and 2026.
Stamp Duties (Repeal) Act 2020 ss 1(2), 2, 3(1)(a), original English:
"any instrument that is subject to stamp duty under the Stamp Duties Act 1920
and which is executed or takes effect before 1 August 2020 remains subject to
stamp duty in accordance with such Act".
Official published Act 16 of 2020, assent 31 July 2020, force 1 August 2020:
https://www.laws.gov.fj/api/show_pdf_lawsaspublished/1018
SHA256 2fdd97c5ac1937acd50925fec3dc86bb8e3c797d9163a995453373589b233a9e.
Core operative words/URLs/hashes/versions/conditions in
owners/FJ/DEPARTURE_STAMP_REVIEW.md and STAMP_SCOPE_REVIEW.md.
Instrument execution/effect dates and saved duty are not computed. A current
rule-year or purchase date cannot establish both instrument dates. Remove the
unconditional 4400 absence, preserve every charge, and disclose this scope.
-/
namespace FjGlobal.StampScope
open TaxKernel TaxKernel.Global

def sourceNote : String :=
  "4400 Stamp Duties (Repeal) Act 2020 ss 1(2), 2, 3(1)(a): framework repealed from 1 August 2020; instruments executed or taking effect before that date retain duty. Both 2025 and 2026; saved instrument liabilities are not computed"

def scope (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.price != 0 || p.assessed > 0) then
    ["4400 stamp duties: instrument execution and effective dates, and any liability saved before 1 August 2020, are not modelled. A purchase date or current tax year alone does not establish the repeal conditions"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    absent := m.absent.filter (fun a => a.oecd != .transactions),
    notes := m.notes ++ [sourceNote],
    unsupported := fun args g => m.unsupported args g ++ scope g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end FjGlobal.StampScope
