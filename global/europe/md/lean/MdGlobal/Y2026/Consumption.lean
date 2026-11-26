import MdGlobal.Consumption
import TaxKernel.Global2

/-!
# Moldova 2026: VAT (5111), (A/B)

Codul fiscal art. 112 alin. (1) (registration threshold, turnover in 12 months), Codul fiscal consolidated text of
20.11.2026 screened: amended by Legea nr. 318 din 29.12.2025 from 1.1.2026 and by Legea nr. 12 din 19.02.2026
from 1.3.2026; current text "a efectuat livrări de mărfuri, servicii în sumă ce depăşeşte 1,7 milioane de lei" (A); PwC
(24.6.2026): "As of 1 March 2026, the threshold for VAT registration has been increased from MDL 1.5 million to MDL 1.7
million" (so MDL 1 500 000 from 1.1.2026). By the line's event date (`Family.dated`).
Rates: art. 96 20 % and 8 % kept. The 8 % list (art. 96 lit. b)) was amended from 1.1.2026 and 1.5.2026; PwC Moldova
corporate other taxes, last reviewed 24.6.2026 (sha256
f6d4fc68...), after both dates, lists at 8 % bread and bakery products, milk and dairy, natural-gas transport and
distribution, biofuels, phytotechnical, horticultural and zootechnical products, and hotels, restaurants and cafes: of the
model's goods only hotels and restaurants are at 8 %, as in 2025. Exemptions as 2025.
-/

namespace MdGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global MdGlobal.Consumption

def vat26 (thr : Int) : Vat := { vat with threshold := thr }

def st26a : String := "Codul fiscal Titlul III art. 96 (20 %, 8 %: of the model's goods hotels and restaurants, PwC 24.6.2026); art. 112 (1) as amended by Legea 318/2025: registration at MDL 1 500 000 from 1.1.2026 (B)"
def st26b : String := "Codul fiscal Titlul III art. 96 (20 %, 8 %: of the model's goods hotels and restaurants, PwC 24.6.2026); art. 112 (1) as amended by Legea 12/2026: registration at MDL 1 700 000 from 1.3.2026 (A)"

def famWith (thr : Int) (st : String) : Family :=
  { name := "5111 Taxa pe valoarea adăugată", covers := [.vat],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [(vat26 thr).basketCharge g.consumption st])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [(vat26 thr).businessCharge g.company st] else []) }

def families : List Family :=
  [Family.dated "5111 Taxa pe valoarea adăugată" [.vat]
    (versions [("2026-01-01", famWith 1500000 st26a), ("2026-03-01", famWith 1700000 st26b)])]

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/-- A company dated `d` selling `t` of standard-rated goods. -/
def coD (d : String) (t : Int) : CanonGlobal :=
  gl ("{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"date\":\"" ++ d ++ "\",\"company\":{\"turnover\":" ++ toString t ++
      ",\"profit\":0,\"sales\":[{\"good\":\"other\",\"net\":" ++ toString t ++ "}]}}")
def dues (fs : List Family) (g : CanonGlobal) : List Int := (fs.flatMap fun f => f.run [] g []).map (·.due)

-- the thresholds: MDL 1 600 000 is above 1 500 000 (January-February 2026) and below 1 700 000 (from March)
#guard (vat26 1500000).net { turnover := 1600000, sales := [{ good := .other, net := 1600000 }] } == 320000
#guard (vat26 1700000).net { turnover := 1600000, sales := [{ good := .other, net := 1600000 }] } == 0
#guard (vat26 1700000).net { turnover := 1700000, sales := [{ good := .other, net := 1700000 }] } == 0
#guard (vat26 1500000).net { turnover := 1500000, sales := [{ good := .other, net := 1500000 }] } == 0
-- 2025: MDL 1 200 000, so 1 300 000 is taxed in 2025 and not in 2026
#guard vat.net { turnover := 1300000, sales := [{ good := .other, net := 1300000 }] } == 260000
#guard (vat26 1500000).net { turnover := 1300000, sales := [{ good := .other, net := 1300000 }] } == 0
-- by the line's date through the dated family
#guard dues families (coD "2026-02-15" 1600000) == [320000]
#guard dues families (coD "2026-07-01" 1600000) == [0]
#guard dues families (coD "2026-07-01" 2000000) == [400000]
-- rates as 2025: hotels 8 %
#guard (vat26 1700000).embedded { good := .hotels, amount := 10800 } == 800

end MdGlobal.Y2026.Consumption
