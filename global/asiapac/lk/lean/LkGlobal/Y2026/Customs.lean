import LkGlobal.Customs

/-! # Sri Lanka 2026: customs import duties (5123)

WTO IDB applied tariff notified by Sri Lanka for 2026 against 2025: 2710.12.90, 2710.19.30, 2710.19.90 (other
light and medium oils) 20 -> 30 %; 3004.90.15, 3004.90.19 (medicaments, retail) 15 -> 10 %; 8703.23 national lines
87032330-87032398 (cars 1 500-3 000 cm3) 20 -> 30 % (87032310/20, with a per-unit alternative, are not modelled). Every
other modelled line equal. The tariff gazette and its effective date were not read: the 2026 rates are applied to every
event of 2026. Preferential rates as in 2025. -/

namespace LkGlobal.Y2026
open TaxKernel TaxKernel.Global LkGlobal.Customs

def idb26 : List (String × Int) :=
  [("27101290", 3000), ("27101930", 3000), ("27101990", 3000), ("30049015", 1000), ("30049019", 1000)]

def rate26 (hs : String) : Option Int :=
  if hs.startsWith "870323" && hs != "87032310" && hs != "87032320" then some 3000 else (idb26.find? (·.1 == hs)).map (·.2)

def tariff26 : TariffRule :=
  { tariff with
    lines := tariff.lines.map fun l => match rate26 l.hs with
      | some r => { l with adValoremBp := r, statute := s!"{l.hs}: {r / 100}.0% (WTO IDB 2026; 2025: {l.adValoremBp / 100}.0%)" }
      | none => l,
    statute := "customs tariff of Sri Lanka as notified to the WTO IDB for 2026 (rates differ from 2025 on 2710.12.90, 2710.19.30, 2710.19.90, 3004.90.15/19 and 8703.23; gazette and effective date not read: B)" }

def customs26 : Family := customsFamily [tariff26] "5123 customs import duty (WTO IDB 2025)"

#guard (tariff26.lines.find? (·.hs == "27101290")).map (·.adValoremBp) == some 3000
#guard (tariff.lines.find? (·.hs == "27101290")).map (·.adValoremBp) == some 2000
#guard (tariff26.lines.find? (·.hs == "30049015")).map (·.adValoremBp) == some 1000
#guard (tariff.lines.find? (·.hs == "30049015")).map (·.adValoremBp) == some 1500
#guard (tariff26.lines.find? (·.hs == "87032352")).map (·.adValoremBp) == some 3000
#guard (tariff.lines.find? (·.hs == "87032352")).map (·.adValoremBp) == some 2000
-- unchanged lines keep their 2025 rate (0901.21 20 %), and exactly 19 lines change
#guard (tariff26.lines.find? (·.hs == "090121")).map (·.adValoremBp) == some 2000
#guard ((tariff.lines.zip tariff26.lines).filter (fun (a, b) => a.adValoremBp != b.adValoremBp)).length == 19

end LkGlobal.Y2026
