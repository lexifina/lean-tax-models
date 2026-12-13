import SaGlobal.Customs

/-! # Saudi Arabia 2026: customs import duty (5123; builder 6, errata reviewer H2, grade B)

The 2025 tariff (WTO IDB 2025) with the MFN changes of the IDB 2026 notification (219 common lines, 207 equal):
sugar 1701.99.11 / .12 0 -> 15 %, powder sugar 1701.99.13 0 -> 20 % (the 1701.99 heading is split into its national
lines, the others staying 0 %); school and other books 4901.99.30 / .60 / .90 0 -> 7 %; 2202.10.14 (now .01-.04) 5 -> 8 %,
2202.10.29 (now .01-.04) 5 -> 6 %. The IDB gives no date of effect: taken for every 2026 event (grade B). -/

namespace SaGlobal.Y2026
open TaxKernel TaxKernel.Global

def lines26 := SaGlobal.tariff.lines.flatMap fun l =>
  if l.hs == HsCode.ofText "170199" then
    [("170199110001", 1500), ("170199110002", 1500), ("170199120001", 1500), ("170199120002", 1500), ("170199130000", 2000),
     ("170199200001", 0), ("170199200002", 0), ("170199200003", 0), ("170199209999", 0), ("170199300000", 0),
     ("170199900000", 0)].map fun (h, r) => { l with hs := h, adValoremBp := r, statute := h ++ ": " ++ toString (r / 100) ++ ".0% (WTO IDB 2026 notification for Saudi Arabia (C682), ttd.wto.org idb member=C682 year=2026 (research y2026/research/sa.json entry 10, reviewer H2; grade B: effective date not in the IDB, GCC/ZATCA act not read; taken for all 2026 events))" }
  else if (["490199300000", "490199600000", "490199900000"] : List HsCode).contains l.hs then
    [{ l with adValoremBp := 700, statute := l.hs.text ++ ": 7.0% (2025: 0.0%; WTO IDB 2026 notification for Saudi Arabia (C682), ttd.wto.org idb member=C682 year=2026 (research y2026/research/sa.json entry 10, reviewer H2; grade B: effective date not in the IDB, GCC/ZATCA act not read; taken for all 2026 events))" }]
  else if l.hs == HsCode.ofText "220210140000" then
    [{ l with adValoremBp := 800, statute := "220210140000 (national lines 220210140001-220210140004 in 2026): 8.0% (2025: 5.0%; WTO IDB 2026 notification for Saudi Arabia (C682), ttd.wto.org idb member=C682 year=2026 (research y2026/research/sa.json entry 10, reviewer H2; grade B: effective date not in the IDB, GCC/ZATCA act not read; taken for all 2026 events))" }]
  else if l.hs == HsCode.ofText "220210290000" then
    [{ l with adValoremBp := 600, statute := "220210290000 (national lines 220210290001-220210290004 in 2026): 6.0% (2025: 5.0%; WTO IDB 2026 notification for Saudi Arabia (C682), ttd.wto.org idb member=C682 year=2026 (research y2026/research/sa.json entry 10, reviewer H2; grade B: effective date not in the IDB, GCC/ZATCA act not read; taken for all 2026 events))" }]
  else [l]

def tariff26 : TariffRule := { SaGlobal.tariff with lines := lines26 }

def customs26 : Family := customsFamily [tariff26] "5123 customs import duty (WTO IDB 2025)"

def customsUnsupported26 (g : CanonGlobal) : List String := tariff26.unknown g

-- each changed rate in 2026, and the same line in the 2025 tariff
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines26.filter (fun l => (HsCode.ofText "1701991").covers l.hs)).map (·.adValoremBp) == [1500, 1500, 1500, 1500, 2000]
#guard (lines26.filter (·.hs == HsCode.ofText "170199200001")).map (·.adValoremBp) == [0]
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "170199")).map (·.adValoremBp) == [0]
#guard (lines26.filter (·.hs == HsCode.ofText "170199")).length == 0
#guard (lines26.filter (·.hs == HsCode.ofText "490199300000")).map (·.adValoremBp) == [700]
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "490199300000")).map (·.adValoremBp) == [0]
#guard (lines26.filter (·.hs == HsCode.ofText "490199110003")).map (·.adValoremBp) == [0]
#guard (lines26.filter (·.hs == HsCode.ofText "220210140000")).map (·.adValoremBp) == [800]
#guard (SaGlobal.tariff.lines.filter (·.hs == HsCode.ofText "220210140000")).map (·.adValoremBp) == [500]
#guard (lines26.filter (·.hs == HsCode.ofText "220210290000")).map (·.adValoremBp) == [600]
#guard (lines26.filter (·.hs == HsCode.ofText "220210120000")).map (·.adValoremBp) == [500]
#guard lines26.length == SaGlobal.tariff.lines.length + 10

end SaGlobal.Y2026
