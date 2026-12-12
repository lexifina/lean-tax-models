import BfGlobal.Model

/-!
# Burkina Faso 2026: texts listed beside the computed charges (builder B7)

Reviewer R6 (`y2026/research/bf.json` entries 0, 3, 14; RESEARCH_ERRATA 'bf 0, 3, new land surcharge'): CGI art. 317 as
rewritten by LF 2025 (loi n° 042-2024/ALT) art. 31; CGI art. 212 as amended by LFR 2025 (loi n° 014-2025/ALT,
promulgated 23.10.2025) art. 6; CGI arts. 279-1 to 279-8 (LFR 2025 art. 7). LF 2026 (loi n° 021-2025/ALT) amends none
of them. The input has no national-air-transport good, no road-freight payment kind and no plot area, use or zone.
-/

namespace BfGlobal.Y2026
open TaxKernel TaxKernel.Global

def airTransportNote26 : String :=
  "CGI art. 317 (as rewritten by LF 2025 art. 31; not amended by LFR 2025 or LF 2026): 10 % also on national air transport; not separable from the transport line, taxed at 18 %"

def roadFreightNote26 : String :=
  "CGI art. 212 as amended by LFR 2025 (loi n° 014-2025/ALT) art. 6: 10 % on sums paid exclusively for road freight of goods; not separable from services, taxed at 20 %"

/-- The 2026 key's listed texts: national air transport (baskets with transport), road freight (companies paying for
services abroad), the land surcharge (land holdings; the 2025 note). -/
def notes26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .transport) then [airTransportNote26] else []) ++
  (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then [roadFreightNote26] else []) ++
  BfGlobal.propertyNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard notes26 { id := "h", household := { id := "h" }, consumption := [{ good := .transport, amount := 1000 }] } == [airTransportNote26]
#guard notes26 { id := "h", household := { id := "h" }, consumption := [{ good := .food, amount := 1000 }] } == []
#guard notes26 { id := "c", entity := .company, household := { id := "c" }, company := { paymentsAbroad := [{ kind := .services, amount := 100 }] } } == [roadFreightNote26]
#guard notes26 { id := "c", entity := .company, household := { id := "c" }, company := { paymentsAbroad := [{ kind := .royalty, amount := 100 }] } } == []
#guard notes26 BfGlobal.cfLandT == [BfGlobal.landSurchargeNote]
#guard notes26 BfGlobal.cfBuiltT == []

end BfGlobal.Y2026
