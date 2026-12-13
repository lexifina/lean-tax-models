import CaGlobal.Model
import TaxKernel.Global2

/-!
# Canada 2026: customs import duties (5123), builder B14 (research ca 5, reviewer H6, B)

CBSA Customs Tariff 2026 (versions effective 1.1.2026 and 1.9.2026; the 6.8.2026 version not read): the MFN rates of all
17 modelled lines equal 2025, so the 2025 tariff lines are kept with the 2026 schedule cited. China Surtax Order (2024)
(Justice Laws, current to 29.10.2026): s. 3, the 100 % surtax on Chinese electric vehicles that the 2025 model flags,
is repealed by SOR/2026-33 from 1.3.2026 ("3 [Repealed, SOR/2026-33, s. 1]"): the flag is kept for lines dated
before 1.3.2026 and dropped after; s. 3.1 (25 % on Schedule 2 steel and aluminium) does not touch the modelled
lines. US surtax orders were not re-read: their flag stays as in 2025 (grade C). The preferential columns are those of
2025 (not re-read for 2026).
-/

namespace CaGlobal.Y2026.Customs
open TaxKernel TaxKernel.Global AmerCommon CaGlobal CaGlobal.Consumption

def tariff26 : TariffRule :=
  { tariff with
    statute := "Customs Tariff (S.C. 1997, c. 36) Schedule, MFN Tariff and preferential tariff treatments (CBSA Customs Tariff 2026, versions effective 1.1.2026 and 1.9.2026: MFN rates of the modelled lines equal 2025; preferential columns as 2025, not re-read; research ca 5, reviewer H6, B; builder B14)" }

def customsF26 : Family := customsFamily [tariff26] "5123 customs import duties (Customs Tariff)"

def families : List Family := [customsF26]

def evHs (hs : String) : Bool :=
  hs.startsWith "870380" || hs.startsWith "870340" || hs.startsWith "870360" || hs.startsWith "870370"

/-- The China Surtax Order s. 3 flag by the line's event date: in force before 1.3.2026 (SOR/2026-33), none after. -/
def chinaEvFlag (date : String) : List String :=
  if decide (date < "2026-03-01") then
    ["China Surtax Order (2024) s. 3: 100 % surtax on Chinese electric vehicles, in force until its repeal by SOR/2026-33 from 1.3.2026, not computed (grade C)"]
  else []

def customsFlags26 (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.flatMap fun ((s, x, c), i) =>
    let hs := (c.hsRaw.code?).getD ""
    if !(x.imported || c.origin != TaxKernel.Global.OriginIn.absent) || tariff26.isDomestic c || !tariff26.takesGood s.good then [] else
    let o := if c.origin == TaxKernel.Global.OriginIn.absent then "not given" else c.origin.text
    let pre := s!"5120 customs duty: line {i + 1} ({s.good.name}), origin {o}, hs {hs}: "
    (if c.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.US) then [pre ++ "United States Surtax Order (2025): a 25 % surtax on listed US goods from 4 March 2025 (most removed from 1 September 2025); the list and the entry date are not read for 2026, not computed (grade C)"] else []) ++
    (if c.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.CN) && evHs hs then (chinaEvFlag (eventDate g)).map (pre ++ ·) else [])

def customsUnknown26 (g : CanonGlobal) : List String := tariff26.unknown g ++ customsFlags26 g

-- the 2025 guards through the 2026 rule: China 18 % (1 525), US and Australia Free
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff26.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"CN\"}")).map (·.due) == [1525]
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"CN\"}")).map (·.due) == [1525]
#guard (tariff26.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"US\"}")).map (·.due) == [0]
#guard (tariff26.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"AU\"}")).map (·.due) == [0]
#guard (customsUnknown26 (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"US\"}")).length == 1
-- the surtax flag either side of 1.3.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (chinaEvFlag "2026-02-28").length == 1
#guard chinaEvFlag "2026-03-01" == []
#guard families.length == 1

end CaGlobal.Y2026.Customs
