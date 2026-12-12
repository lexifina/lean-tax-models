import PlGlobal.Property

/-!
# Poland 2026: podatek od nieruchomości (4100, local rate input) and PCC (4400)

* **4100**: Obwieszczenie Ministra Finansów i Gospodarki z 1.8.2025, **M.P. 2025 poz. 726** ("górne granice stawek
  kwotowych … na rok 2026"): art. 5 ust. 1 pkt 1 lit. c (other land) "0,77 zł", pkt 2 lit. a (residential buildings) "1,25
  zł" per m² (2025: 0,73 and 1,19). The ustawa o podatkach i opłatach lokalnych (t.j. Dz.U. 2025 poz. 707) is otherwise
  unchanged for 2026 (its amending act Dz.U. 2026 poz. 1354 applies from 1.1.2027).
* **4400** PCC: t.j. **Dz.U. 2026 poz. 191**, art. 7 ust. 1 pkt 1 lit. a "– 2 %" unchanged (the 2025 family is reused);
  Dz.U. 2026 poz. 1354 art. 3 raises the art. 9 pkt 6 exemption for sales of movables from 1000 to 3000 zł (movables are
  not modelled).
-/

namespace PlGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def lfw4100P0 : LocalTax :=
  { PlGlobal.Property.lfw4100P0 with
    maxNum := 125,
    statute := "ustawa o podatkach i opłatach lokalnych art. 5 ust. 1 pkt 2 lit. a; M.P. 2025 poz. 726 (residential buildings: at most 1,25 zł/m² in 2026)" }
def lfw4100P1 : LocalTax :=
  { PlGlobal.Property.lfw4100P1 with
    maxNum := 77,
    statute := "ustawa o podatkach i opłatach lokalnych art. 5 ust. 1 pkt 1 lit. c; M.P. 2025 poz. 726 (other land: at most 0,77 zł/m² in 2026)" }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Podatek od nieruchomości (local rate input, framework pass)", covers := [.propertyRecurrent],
     run := fun args g prev => lfw4100P0.charges g ++ lfw4100P1.charges g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty then ["sales subject to VAT (new dwellings from developers) are outside PCC (art. 2 pkt 4): not separated; the 6 % rate for multiple dwellings not modelled"] else [])
  ++ lfw4100P0.unknown g ++ lfw4100P1.unknown g

def lfwG := PlGlobal.Property.lfwG
def caseLine (kind key : String) (area : Nat) (rate : String) : String :=
  "{\"id\":\"h\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\""
    ++ kind ++ "\",\"value\":600000,\"areaM2\":" ++ toString area ++ "}],\"localRates\":{\"" ++ key ++ "\":{\"rate\":" ++ rate
    ++ ",\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2026-01-01\",\"municipality\":\"(case input)\"}}}"
-- 1,25 zł/m² is within the 2026 maximum and above the 2025 one (the year boundary); 0,77 zł/m² for land
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lfw4100P0.charges (lfwG (caseLine "home" "propertyTax" 100 "1.25"))).map (·.due) == [125]
#guard (PlGlobal.Property.lfw4100P0.charges (lfwG (caseLine "home" "propertyTax" 100 "1.25"))).isEmpty
#guard (lfw4100P0.charges (lfwG (caseLine "home" "propertyTax" 100 "1.26"))).isEmpty
#guard (lfw4100P1.charges (lfwG (caseLine "land" "propertyTaxLand" 1000 "0.77"))).map (·.due) == [770]

end PlGlobal.Y2026.Property
