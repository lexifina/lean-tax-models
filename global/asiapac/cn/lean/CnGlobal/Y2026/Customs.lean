import CnGlobal.Customs

/-!
# China, event year 2026: customs import duties (5123)

Research reviewer H2 (y2026/RESEARCH_ERRATA.md, 2026-11-22), builder 6: the Customs Tariff of the PRC (2026) gives MFN rates
equal to the 2025 pack on every modelled line (2710.1911 and 2710.1923 split into new national codes at the same rates);
whisky (national line 22083000) has a provisional rate of 5 % from 2 February 2026 (Customs Tariff Commission of the State
Council announcement 2026 No. 1), 10 % MFN before. Provisional rates on 2710.1220 / 2710.1924 are not in the pack (noted).
Preferences and every other line as in 2025 (CnGlobal/Customs.lean).
-/

namespace CnGlobal.Y2026.Customs
open TaxKernel TaxKernel.Global

def whisky0 : TariffLine :=
  { hs := "220830", adValoremBp := 1000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 2),
    statute := "2208.30 (national line 22083000): MFN 10.0% (Customs Tariff of the PRC 2026), to 1 February 2026" }

def whisky1 : TariffLine :=
  { hs := "220830", adValoremBp := 500, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 2),
    statute := "2208.30 (national line 22083000): provisional rate 5.0% from 2 February 2026 (Customs Tariff Commission announcement 2026 No. 1)" }

def lines26 : List TariffLine :=
  CnGlobal.Customs.tariff.lines.flatMap fun l => if l.hs == HsCode.ofText "220830" then [whisky0, whisky1] else [l]

def tariff26 : TariffRule :=
  { CnGlobal.Customs.tariff with lines := lines26, statute := "Customs Tariff of the PRC (2026): MFN rates equal to the WTO IDB 2025 lines of the pack (reviewer H2, A); whisky provisional 5 % from 2.2.2026" }

def families : List Family := [customsFamily [tariff26] "5123 customs import duty (WTO IDB 2025)"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lines26.length == CnGlobal.Customs.tariff.lines.length + 1
#guard (lines26.filter fun l => l.hs == HsCode.ofText "220830").map (fun l => (l.adValoremBp, l.validFrom, l.validTo)) == [(1000, none, (some (TaxKernel.Global.CalDay.ymd 2026 2 2))), (500, (some (TaxKernel.Global.CalDay.ymd 2026 2 2)), none)]
#guard (CnGlobal.Customs.tariff.lines.filter fun l => l.hs == HsCode.ofText "220830").map (fun l => l.adValoremBp) == [1000]

end CnGlobal.Y2026.Customs
