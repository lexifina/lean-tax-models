import MuGlobal.Customs

/-! # Mauritius 2026: customs import duty (5123; builder B8, reviewer R6 mu 13 changed B; builder B7 leftover)
The 2025 tariff (WTO IDB 2025) with the preference rows the WTO IDB 2026 notification for Mauritius (C480) changes
(research `y2026/research/mu.json` entry 13; research_r/cmp_all_r6.py C480: 77 national lines in both years, 0 MFN and
19 preference rows differ): China - Mauritius FTA, the nine wine lines 2204.21.11-.99 3 % -> 0 % and 2208.30 (both
national lines) 6 % -> 0 %; Mauritius - UAE FTA, 2204.21.13, .19, .92, .93, .94, .99 12 % -> 9 % and 2208.30 24 % ->
18 % (2204.21.11, .12, .91 stay 7,5 %). MFN rows unchanged. The IDB gives no date of effect within 2026: taken for every
2026 event (calendar event period of key 2026), grade B. -/

namespace MuGlobal.Y2026
open TaxKernel TaxKernel.Global

def ev26 : String := "; 2026: WTO IDB applied tariff notified by Mauritius for 2026 (C480; research y2026/research/mu.json entry 13, reviewer R6; grade B)"

/-- L057 (reviewer D16 2026-12-12): the 2026 preference list: the China and UAE regimes rebuilt by identity (`MuGlobal.prefCn`,
`MuGlobal.prefAe`), the others as in 2025; the `#guard`s below check it equals the former name-matching map. -/
def prefs26 : List TariffPreference :=
  MuGlobal.prefsBefore ++ [{ MuGlobal.prefCn with byHs := [("22042111", 0), ("22042112", 0), ("22042113", 0), ("22042119", 0), ("22042191", 0), ("22042192", 0), ("22042193", 0), ("22042194", 0), ("22042199", 0), ("220830", 0)], statute := MuGlobal.prefCn.statute ++ ev26 },
    { MuGlobal.prefAe with byHs := [("22042111", 750), ("22042112", 750), ("22042113", 900), ("22042119", 900), ("22042191", 750), ("22042192", 900), ("22042193", 900), ("22042194", 900), ("22042199", 900), ("220830", 1800)], statute := MuGlobal.prefAe.statute ++ ev26 }] ++ MuGlobal.prefsAfter

/-- the former name-matching map, kept for the `#guard`s only -/
private def d16Prefs26Text : List TariffPreference := MuGlobal.tariff.preferences.map fun p =>
  if p.name == "China - Mauritius free trade agreement" then { p with byHs := [("22042111", 0), ("22042112", 0), ("22042113", 0), ("22042119", 0), ("22042191", 0), ("22042192", 0), ("22042193", 0), ("22042194", 0), ("22042199", 0), ("220830", 0)], statute := p.statute ++ ev26 }
  else if p.name == "Mauritius - United Arab Emirates free trade agreement" then { p with byHs := [("22042111", 750), ("22042112", 750), ("22042113", 900), ("22042119", 900), ("22042191", 750), ("22042192", 900), ("22042193", 900), ("22042194", 900), ("22042199", 900), ("220830", 1800)], statute := p.statute ++ ev26 }
  else p

-- provenance: property (L057 reviewer D16: the 2026 preference list built by identity equals the former name-matching map, field by field, and the 2025 list is the same records in the same order)
#guard prefs26.length == d16Prefs26Text.length && (prefs26.zip d16Prefs26Text).all fun (a, b) =>
  a.name == b.name && a.partners == b.partners && a.rateBp == b.rateBp && a.byHs == b.byHs && a.hsOnly == b.hsOnly &&
  a.hsExcept == b.hsExcept && a.keepSpecific == b.keepSpecific && a.statute == b.statute
#guard (MuGlobal.tariff.preferences.map (·.name)).length == 6 && ((MuGlobal.tariff.preferences.map (·.name)).filter (· == MuGlobal.prefCn.name)).length == 1 &&
  ((MuGlobal.tariff.preferences.map (·.name)).filter (· == MuGlobal.prefAe.name)).length == 1

def tariff26 : TariffRule := { MuGlobal.tariff with preferences := prefs26 }

def customs26 : Family := customsFamily [tariff26] "5123 customs import duties"

def customsUnsupported26 (g : CanonGlobal) : List String := tariff26.unknown g

-- wine 2204.21.13, customs value 12 345: from CN 0 in 2026 (3 % = 370 in 2025); from AE 9 % = 1 111 (12 % = 1 481)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff26.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042113\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [0]
#guard (MuGlobal.tariff.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042113\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [370]
#guard (tariff26.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042113\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due) == [1111]
#guard (MuGlobal.tariff.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042113\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due) == [1481]
-- 2204.21.11 from AE: 7,5 % in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff26.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042111\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due) == (MuGlobal.tariff.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":24690,\"hs\":\"22042111\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due)
-- spirits 2208.30 from AE: 18 % = 2 222 (24 % = 2 962); from JP (MFN 30 %): 3 703 in both years
#guard (tariff26.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":24690,\"hs\":\"220830\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due) == [2222]
#guard (MuGlobal.tariff.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":24690,\"hs\":\"220830\",\"origin\":\"AE\",\"customsValue\":12345}]}")).map (·.due) == [2962]
#guard (tariff26.charges (MuGlobal.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":24690,\"hs\":\"220830\",\"origin\":\"JP\",\"customsValue\":12345}]}")).map (·.due) == [3703]
#guard prefs26.length == MuGlobal.tariff.preferences.length

end MuGlobal.Y2026
