import AoGlobal.Customs

/-! # Angola 2026: customs import duty (5123; builder B7, reviewer R6 ao 12, grade A)
Lei 14/25 (OGE 2026) art. 31 n.º 3: for the 2026 financial year the customs duty is at least 5 % (free goods, benefits
and State imports excepted); Anexo III amends the Pauta: 2710.12.11-15 and 2710.19.21/23/29, 8471.30.00, 8517.13.00 and
8703.23.31 2 % -> 5 %; 4901.99.90 10 % -> free (research `y2026/research/ao.json` entry 12, page images read by reviewer R6).
The 2025 tariff (WTO IDB 2025) with every line at more than 0 % and less than 5 % raised to 5 % and 4901.99.90 free;
free lines and the SADC preference unchanged. From 1.1.2026 (the OGE year). -/

namespace AoGlobal.Y2026
open TaxKernel TaxKernel.Global

def custCite26 : String :=
  "Lei 14/25 (OGE 2026) art. 31 n.º 3 (minimum duty 5 % in 2026) and Anexo III (2710.12.11-15, 2710.19.21/23/29, 8471.30.00, 8517.13.00, 8703.23.31 2 % -> 5 %; 4901.99.90 10 % -> free) (reviewer R6 ao 12, A)"

def custLines26 := AoGlobal.tariff.lines.map fun l =>
  if l.hs == HsCode.ofText "49019990" then { l with adValoremBp := 0, statute := l.statute ++ "; 2026: free (" ++ custCite26 ++ ")" }
  else if 0 < l.adValoremBp && l.adValoremBp < 500 then { l with adValoremBp := 500, statute := l.statute ++ "; 2026: 5 % (" ++ custCite26 ++ ")" }
  else l

def custTariff26 : TariffRule := { AoGlobal.tariff with lines := custLines26 }

def customs26 : Family := customsFamily [custTariff26] "5123 customs import duties"

def customsUnsupported26 (g : CanonGlobal) : List String := custTariff26.unknown g

def custLine (hs : String) : CanonGlobal :=
  AoGlobal.custT ("{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":20000,\"hs\":\"" ++ hs ++ "\",\"origin\":\"CN\",\"customsValue\":10000}]}")

-- smartphone (8517.13) from CN, customs value 10 000: 5 % = 500 in 2026, 2 % = 200 through the 2025 tariff
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (custTariff26.charges (custLine "851713")).map (·.due) == [500]
#guard (AoGlobal.tariff.charges (custLine "851713")).map (·.due) == [200]
-- other printed books (4901.99.90): free in 2026, 10 % = 1 000 in 2025
#guard (custTariff26.charges (custLine "49019990")).map (·.due) == [0]
#guard (AoGlobal.tariff.charges (custLine "49019990")).map (·.due) == [1000]
-- clothing (6109.10, 40 %) and a free line (3004.90) unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (custTariff26.charges (custLine "610910")).map (·.due) == (AoGlobal.tariff.charges (custLine "610910")).map (·.due)
#guard (custTariff26.charges (custLine "300490")).map (·.due) == [0]
-- the five 2 % lines are now 5 %; no line between 0 and 5 % is left
#guard (AoGlobal.tariff.lines.filter fun l => l.adValoremBp == 200).length == 5
#guard (custLines26.filter fun l => 0 < l.adValoremBp && l.adValoremBp < 500).length == 0

-- provenance: statute (Lei 14/25 (OGE 2026) art. 31 n.º 3: 'a taxa mínima de direitos aduaneiros para o Exercício Económico 2026 é fixada em 5%'; 8517.13 at customs value 10 000 -> 5 % = 500)
#guard (custTariff26.charges (custLine "851713")).map (·.due) == [500]
end AoGlobal.Y2026
