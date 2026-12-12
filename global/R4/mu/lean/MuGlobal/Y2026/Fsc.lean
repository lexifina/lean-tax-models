import MuGlobal.Other
import MuGlobal.Corporate

/-!
# Mauritius 2026: fair share contribution (1200) and the new TDS items, builder B16 (research mu 10, 3, reviewer R13, A)

Finance Act 2026 (Act 14 of 2026) s. 25 (o) replaces VAT Act s. 53N (1) with effect from 13.8.2026 (MRA VAT Act
consolidation endnote 330): "every company having chargeable income exceeding 24 million rupees in an accounting year
shall be liable"; the supplies test (supplies above Rs 24 million or VAT registration) of the 2025 text is gone; rates
unchanged (5 % for Part IV companies). The key-2026 period of this entry is calendar 2026 (summary `period`); its levy
is represented as the final annual assessment for a company closing accounts on31December2026.
Read MRA consolidated VATAct53M defines the accountingyear by annualclosing;53N(8) covers income1July2025-30June2028;
53P(1),(4),(5) require a fourth-quarter statement on the whole accountingyear with credit for the firstthree payments;
53P(6),(7) prorate months outside53N(8). All calendar2026 months are within that interval. Endnote330 states the
new eligibility test starts13August2026. The current test is applied at the final assessment; interim payment
eligibility and noncalendar closing dates are not computed. The family keeps its2025 name; its charge names the2026 test.

Finance Act 2026 s. 7 (o), (p), (y), from 13.8.2026: two new TDS items (Sixth Schedule item 15, payments to an ICT
services provider above Rs 300,000, 1 %; item 16, advertising, promotion, endorsement or marketing through social media or
digital content, 5 %, also to non-residents, s. 111C (4)): neither payment kind is an input of the model: listed.
-/

namespace MuGlobal.Y2026.Fsc
open TaxKernel TaxKernel.Global

def fsc26 : Family :=
  { R4.profitLevyFamily .cit "Fair share contribution on companies (5 % of chargeable income exceeding Rs 24 million)" 500 "Value Added Tax Act s. 53N (1) as replaced by the Finance Act 2026 (Act 14 of 2026) s. 25 (o), from 13.8.2026: every company with chargeable income exceeding Rs 24 million in an accounting year (no supplies test); 5 % (s. 53M-53N); Read MRA consolidated VATAct53M,53N(8),53P(1),(4)-(7),endnote330: calendar2026 final annual assessment on wholechargeableincome, credit for interim payments; all12months within1July2025-30June2028. Currenteligibility applied at finalassessment; interim/noncalendar allocation uncomputed" (-1) (24000000)
    with name := MuGlobal.fsc.name }

def families : List Family := [fsc26]

/-- The new TDS items are not payment kinds: listed on company lines paying for services abroad. -/
def tdsNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company || !(g.company.paymentsAbroad.any (·.kind == .services)) then [] else
  ["1200 Tax deduction at source: Finance Act 2026 s. 7 (o), (p), (y), from 13.8.2026: payments to an ICT services provider above Rs 300,000 (1 %, Sixth Schedule item 15) and for advertising, promotion, endorsement or marketing through social media (5 %, item 16, also to non-residents): not computed: not payment kinds of the model"]

def co (t p : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := t, profit := p } }
def due (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

-- the family keeps the 2025 name
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fsc26.name == MuGlobal.fsc.name
-- Chargeable income Rs 25 m on supplies of Rs 30 m: 2026 full year, 2025 six months (VAT Act ss. 53N(8), 53P(7)).
#guard due fsc26 (co 30000000 25000000) == [1250000]
#guard due MuGlobal.fsc (co 30000000 25000000) == [625000]
-- the boundary: exactly Rs 24 m is not liable in either year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due fsc26 (co 30000000 24000000) == []
-- supplies of Rs 20 m, chargeable income Rs 30 m: liable from 2026 (no supplies test), not in 2025
#guard due fsc26 (co 20000000 30000000) == [1500000]
#guard due MuGlobal.fsc (co 20000000 30000000) == []
#guard (fsc26.run [] { id := "h", household := { id := "h" } } []).length == 0

end MuGlobal.Y2026.Fsc
