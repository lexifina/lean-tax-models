import SaGlobal.Customs
import SaGlobal.Y2026.Customs
import SaGlobal.Y2026.Social

/-! # Pins of tariff and GOSI literals (agent O5D, 13 Dec 2026)
Each guard pins the ad valorem rate (basis points) of one 12-digit national line: rate_raw "5.0%" = 500 bp.
A basket line cannot carry a 12-digit hs (kernel: "not an HS code of 2, 4, 6, 8 or 10 digits"),
so these lines are pinned in the table, not through a charge; the comment's x 1,000,000 figure is the duty the rate gives.
2025 rates: WTO IDB applied MFN tariff notified by Saudi Arabia (C682) for 2025, held pack
global/customs/packs/sa.json (sha256 7a3cb097ba086751d4a76cc1a3fb9629a70018ee19433958d8370a88d90ec836),
field hs.<6>.national[tl].mfn[0].rate_raw, source ttd.wto.org/en/data/idb/applied-duties?member=C682&year=2025.
2026 changes: global/y2026/research/sa.json (sha256 fcdda94b...5185), IDB 2026 notification quotes. -/

namespace SaGlobal.PinsO5D
open TaxKernel TaxKernel.Global

-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210130000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210130000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210180000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210180000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210210000 "6.0%"; 1,000,000 x 6.0% = 60000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210210000")).map (·.adValoremBp) == [600]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210220000 "6.0%"; 1,000,000 x 6.0% = 60000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210220000")).map (·.adValoremBp) == [600]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210230000 "6.0%"; 1,000,000 x 6.0% = 60000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210230000")).map (·.adValoremBp) == [600]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210240000 "6.0%"; 1,000,000 x 6.0% = 60000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210240000")).map (·.adValoremBp) == [600]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210250000 "6.0%"; 1,000,000 x 6.0% = 60000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210250000")).map (·.adValoremBp) == [600]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210290000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210290000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210920000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210920000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 220210990000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210990000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110004 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110004")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110005 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110005")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110006 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110006")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110007 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110007")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110008 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110008")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110009 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110009")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110010 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110010")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110011 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110011")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110012 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110012")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110013 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110013")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110014 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110014")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019110015 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019110015")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019119999 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019119999")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120003 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120003")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120004 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120004")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120005 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120005")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120006 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120006")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120007 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120007")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120008 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120008")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019120009 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019120009")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019129999 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019129999")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130003 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130003")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130004 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130004")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130005 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130005")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130006 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130006")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130007 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130007")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130008 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130008")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130009 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130009")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130010 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130010")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130011 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130011")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130012 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130012")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130013 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130013")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130014 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130014")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130015 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130015")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130016 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130016")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130017 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130017")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019130018 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019130018")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019139999 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019139999")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019140001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019140001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019140002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019140002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019149999 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019149999")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019150001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019150001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019150002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019150002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019190001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019190001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019190002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019190002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019199999 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019199999")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019910001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019910001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019910002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019910002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920004 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920004")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920005 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920005")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920006 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920006")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019920007 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019920007")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019930001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019930001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019930002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019930002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019940000 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019940000")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950004 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950004")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950005 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950005")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950006 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950006")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950007 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950007")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950008 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950008")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950009 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950009")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950010 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950010")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950011 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950011")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019950012 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019950012")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019960001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019960001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019960002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019960002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019960003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019960003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019970001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019970001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019970002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019970002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019970003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019970003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019979999 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019979999")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019980001 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019980001")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019980002 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019980002")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019980003 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019980003")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019980004 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019980004")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019980005 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019980005")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019989999 "10.0%"; 1,000,000 x 10.0% = 100000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019989999")).map (·.adValoremBp) == [1000]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019990001 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019990001")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019990002 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019990002")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019990003 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019990003")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019990004 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019990004")).map (·.adValoremBp) == [500]
-- provenance: statute (WTO IDB 2025, MFN statutory duty, line 271019999999 "5.0%"; 1,000,000 x 5.0% = 50000)
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "271019999999")).map (·.adValoremBp) == [500]

-- 2026 key on the same lines: research y2026/research/sa.json (IDB 2026 against IDB 2025: 219 common lines, 207 equal; changed 2202.10.14 5 -> 8 %, "220210140001 8.0%"; 2202.10.29 5 -> 6 %); all other lines here unchanged
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210130000: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210130000")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210180000: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210180000")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210210000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210210000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210220000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210220000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210230000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210230000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210240000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210240000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210250000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210250000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210290000: 6.0% x 1,000,000 = 60000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210290000")).map (·.adValoremBp) == [600]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210920000: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210920000")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 220210990000: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "220210990000")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110004: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110004")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110005: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110005")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110006: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110006")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110007: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110007")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110008: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110008")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110009: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110009")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110010: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110010")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110011: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110011")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110012: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110012")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110013: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110013")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110014: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110014")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019110015: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019110015")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019119999: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019119999")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120003: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120003")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120004: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120004")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120005: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120005")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120006: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120006")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120007: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120007")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120008: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120008")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019120009: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019120009")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019129999: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019129999")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130003: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130003")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130004: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130004")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130005: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130005")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130006: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130006")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130007: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130007")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130008: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130008")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130009: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130009")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130010: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130010")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130011: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130011")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130012: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130012")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130013: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130013")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130014: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130014")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130015: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130015")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130016: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130016")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130017: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130017")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019130018: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019130018")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019139999: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019139999")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019140001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019140001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019140002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019140002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019149999: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019149999")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019150001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019150001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019150002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019150002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019190001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019190001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019190002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019190002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019199999: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019199999")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019910001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019910001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019910002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019910002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920004: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920004")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920005: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920005")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920006: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920006")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019920007: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019920007")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019930001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019930001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019930002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019930002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019940000: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019940000")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950004: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950004")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950005: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950005")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950006: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950006")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950007: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950007")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950008: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950008")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950009: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950009")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950010: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950010")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950011: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950011")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019950012: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019950012")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019960001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019960001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019960002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019960002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019960003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019960003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019970001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019970001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019970002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019970002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019970003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019970003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019979999: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019979999")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019980001: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019980001")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019980002: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019980002")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019980003: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019980003")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019980004: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019980004")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019980005: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019980005")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019989999: 10.0% x 1,000,000 = 100000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019989999")).map (·.adValoremBp) == [1000]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019990001: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019990001")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019990002: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019990002")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019990003: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019990003")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019990004: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019990004")).map (·.adValoremBp) == [500]
-- provenance: statute (IDB 2026 notification via research sa.json; line 271019999999: 5.0% x 1,000,000 = 50000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "271019999999")).map (·.adValoremBp) == [500]

-- 2026 split of 1701.99 (Y2026/Customs.lean lines26): research sa.json quote "170199130000 - - - - Powder 20.0%", 1701.99.11/.12 15 %, others 0 %
-- provenance: statute (IDB 2026 notification for C682, line 170199110001: 15.0%; 1,000,000 x 15.0% = 150000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199110001")).map (·.adValoremBp) == [1500]
-- provenance: statute (IDB 2026 notification for C682, line 170199110002: 15.0%; 1,000,000 x 15.0% = 150000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199110002")).map (·.adValoremBp) == [1500]
-- provenance: statute (IDB 2026 notification for C682, line 170199120001: 15.0%; 1,000,000 x 15.0% = 150000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199120001")).map (·.adValoremBp) == [1500]
-- provenance: statute (IDB 2026 notification for C682, line 170199120002: 15.0%; 1,000,000 x 15.0% = 150000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199120002")).map (·.adValoremBp) == [1500]
-- provenance: statute (IDB 2026 notification for C682, line 170199130000: 20.0%; 1,000,000 x 20.0% = 200000)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199130000")).map (·.adValoremBp) == [2000]
-- provenance: statute (IDB 2026 notification for C682, line 170199200001: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199200001")).map (·.adValoremBp) == [0]
-- provenance: statute (IDB 2026 notification for C682, line 170199200002: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199200002")).map (·.adValoremBp) == [0]
-- provenance: statute (IDB 2026 notification for C682, line 170199200003: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199200003")).map (·.adValoremBp) == [0]
-- provenance: statute (IDB 2026 notification for C682, line 170199209999: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199209999")).map (·.adValoremBp) == [0]
-- provenance: statute (IDB 2026 notification for C682, line 170199300000: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199300000")).map (·.adValoremBp) == [0]
-- provenance: statute (IDB 2026 notification for C682, line 170199900000: 0.0%; 1,000,000 x 0.0% = 0)
#guard (SaGlobal.Y2026.lines26.filter (·.hs == HsCode.ofText "170199900000")).map (·.adValoremBp) == [0]

-- GOSI 2026, non-national under Law 1421H: occupational hazards only.
-- Law 1421H art. 18(1) (held law/sa_boe_si1421_2025.txt line 252): "تُحدَّد اشتِراكات فرع الأخطار المِهنية بـ(2%) باثنين في المائة من أجر المُشترِك ... على عاتق صاحِب العمل"
-- wages 123,457 (below the 540,000 yearly ceiling): 123,457 x 2 % = 2,469.14 -> 2,469 (rounded down)
-- provenance: statute (Social Insurance Law 1421H art. 18(1), 2 %)
def gF : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := 123457 }] }, raw := (Lean.Json.parse "{\"nationality\": \"foreign\"}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SaGlobal.Y2026.social26.run [] gF []).map (·.due) == [2469]
-- wages 987,654 above the ceiling: SAR 45,000 x 12 = 540,000 x 2 % = 10,800 (Law 1421H art. 19(1)(b) ceiling)
-- provenance: statute (Social Insurance Law 1421H arts. 18(1), 19(1)(b))
def gF2 : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := 987654 }] }, raw := (Lean.Json.parse "{\"nationality\": \"foreign\"}").toOption.getD Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SaGlobal.Y2026.social26.run [] gF2 []).map (·.due) == [10800]
-- the scheme name "1445" in the missing-input note (Y2026/Social.lean line 38) is a message text, pinned by its exact wording
-- provenance: property (message names the Law 1445H scheme flag the input must carry)
#guard (SaGlobal.Y2026.socialUnsupported26 { id := "t", household := { id := "t", adults := [{ wages := 1000 }] } }).head? == some "GOSI: every worker taken as an existing contributor (Law 1421H); a worker first insured from 3/7/2024 needs gosiScheme \"1445\" (annuities 9.5 % / 10 % in 2026)"

end SaGlobal.PinsO5D
