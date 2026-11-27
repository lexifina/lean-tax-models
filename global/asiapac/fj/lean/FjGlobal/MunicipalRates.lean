import FjGlobal.MF

/-!
# Fiji municipal rates: framework disclosure, 2025 and 2026

Local Government Act1972 ss58-61,72,75. Original English s58:
"A Council may from time to time make and levy a general rate ... on the
unimproved value of all rateable land within the municipality"; s61(2):
"shall be assessed upon the unimproved value of such land".
Official s58 read26November2026, lastprintedamendment24December1980:
https://www.laws.gov.fj/api/retrieve_html/LOF.CAP125.LGOAFJ72.S58
SHA256 40fe39af27ac66e6f3a982ccea095237dfcf13458306306d3059ba4f3c054fa4.
Official s61:
https://www.laws.gov.fj/api/retrieve_html/LOF.CAP125.LGOAFJ72.S61
SHA256 23a67a1b4f8aa9caef80929ec22bd72785b6d361b6c65fa60ad9dfec9f63af4d.
Both-year history, exemptions, publication and liability conditions read in
owners/FJ/MUNICIPAL_REVIEW.md. Sub-national level: Fiji municipal councils,
within each city/town municipality. No annual municipal rate selected.

The generated model's blanket4100absence conflicts with Property.lean's own
statement that municipal rates are not modelled. Keep4100uncomputed and report
nonzero real-property assets whose place/rate/valuation/exemption is unknown.
No charge or statutory maximum is used as an actual tariff.
-/

namespace FjGlobal.MunicipalRates
open TaxKernel TaxKernel.Global

def unknown (g : CanonGlobal) : List String :=
  if g.assets.any (fun a => a.kind.isRealEstate && (a.value != 0 || a.assessed > 0)) then
    ["4100 municipal property rates: council area, published annual rate, unimproved valuation, exemptions and owner/lessee liability not computed"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    absent := m.absent.filter (fun a => a.oecd != .propertyRecurrent),
    unsupported := fun args g => m.unsupported args g ++ unknown g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end FjGlobal.MunicipalRates
