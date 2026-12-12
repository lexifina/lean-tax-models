import AoGlobal.Model
import TaxKernel.Global2

/-! # Angola 2026: Imposto Especial de Consumo (5121) and Imposto Predial on transfers (4400) (builder B5)

Reviewer R5 rows ao 9, 3, 8 (RESEARCH_ERRATA 2026-11-23): Lei 14/25 (OGE 2026, DR I Série 244 of 30.12.2025, in force
1.1.2026, art. 43.º) read against OGE 2025 (Lei 18/24):
* art. 34.º and Anexo IV (page image read): for the 2026 financial year IEC 25 % on every 22.08 line (spirits) and 50 %
  on every 24.01-24.03 line (tobacco), against 8 % and 25 % in Lei 16/21 Anexo I; other IEC lines untouched. Key 2026
  holds only 2026 events, so the rates need no window.
* art. 27.º: transfers of property "para fins habitacionais" exempt from Imposto Predial up to Kz 40 000 000 and at half
  the rate (1 %) above Kz 40 000 000 up to Kz 100 000 000; other transfers 2 % (Código do Imposto Predial arts. 15.º,
  18.º). A purchase of kind `home` is taken as housing; other real estate bought for housing is not identified (listed).
  No end date stated.
* art. 35.º (IVA): mobile instant-payment transactions exempt from IVA and Selo: not an input (listed); code rates (14 /
  7 / 5 / 1 %) untouched, so the IVA family is reused (`.same` in Y2026/Model.lean).
-/

namespace AoGlobal.Y2026
open TaxKernel TaxKernel.Global AoGlobal

def evIec : String :=
  "2026: Lei 14/25 (OGE 2026) art. 34.º and Anexo IV change only spirits and tobacco; this Lei 16/21 Anexo I rate unchanged (reviewer R5 ao 9, A)"

def accises26 : List R4.Exc :=
  accises.map fun e =>
    if e.good == .spirits then
      { e with advBp := 2500, statute := "Lei 14/25 (OGE 2026) art. 34.º, Anexo IV: 22.08 25 % for the 2026 financial year (Lei 16/21 Anexo I: 8 %)" }
    else if e.good == .cigarettes then
      { e with advBp := 5000, statute := "Lei 14/25 (OGE 2026) art. 34.º, Anexo IV: 24.01-24.03 50 % for the 2026 financial year (Lei 16/21 Anexo I 2402.20.00: 25 %)" }
    else { e with statute := e.statute ++ "; " ++ evIec }

def excise26 : Family := R4.exciseFamily "Imposto Especial de Consumo" accises26

def stPredial26 : String :=
  "Código do Imposto Predial (Lei 20/20) arts. 15.º, 18.º (2 %); Lei 14/25 (OGE 2026, in force 1.1.2026) art. 27.º: transfers for housing exempt up to Kz 40 000 000, rate reduced by 50 % (1 %) above Kz 40 000 000 to Kz 100 000 000 (reviewer R5 ao 3, A)"

/-- Lei 14/25 art. 27.º on the transfer value (the larger of price and assessed value, as in 2025). -/
def predialBp26 (k : AssetKind) (v : Int) : Int :=
  if k == .home then (if v ≤ 40000000 then 0 else if v ≤ 100000000 then 100 else 200) else 200

def ipTransmissao26 : Family :=
  { name := ipTransmissao.name, covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter (fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind)).map fun (p, i) =>
        charge .transactions "Imposto Predial on the transfer of immovable property (2 %)" (max p.price p.assessed) id
          (fun y => divR .down (predialBp26 p.kind (max p.price p.assessed) * pos y) BP)
          (event := s!"purchase {i + 1}") (statute := stPredial26) }

def notes26 (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind == .realEstate || p.kind == .land) then
    ["Imposto Predial on transfers: only purchases of kind home are taken as housing (Lei 14/25 art. 27.º); other real estate bought for housing is charged 2 %"] else [])
  ++ (if g.consumption.isEmpty then [] else
    ["IVA: transactions on mobile instant-payment platforms are exempt from 2026 (Lei 14/25 art. 35.º): not an input"])

-- guards (builder B5)
def sp (gd : Good) (abv : Int) : List Spend := [{ good := gd, amount := 10000, quantity := 1000, abvBp := abv }]
-- spirits 10 000 at 40 % vol: 25 % of 7 016 = 1 754 (2025: 8 %, 649); cigarettes 10 000: 50 % of 5 847 = 2 923 (2025: 1 754)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 (sp .spirits 4000) []).map (·.due) == [1754]
#guard (R4.exciseCharges accises (sp .spirits 4000) []).map (·.due) == [649]
#guard (R4.exciseCharges accises26 (sp .cigarettes 0) []).map (·.due) == [2923]
#guard (R4.exciseCharges accises (sp .cigarettes 0) []).map (·.due) == [1754]
-- beer unchanged: 4 % (337 in both)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 (sp .beer 500) []).map (·.due) == (R4.exciseCharges accises (sp .beer 500) []).map (·.due)
#guard excise26.name == excise.name && ipTransmissao26.name == ipTransmissao.name
def pt (k : AssetKind) (v : Int) : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := k, price := v }] }
-- housing 40 000 000: exempt; 40 000 001 and 100 000 000: 1 %; 100 000 001: 2 %; other real estate 30 000 000: 2 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [40000000, 40000001, 100000000, 100000001].map (fun v => (ipTransmissao26.run [] (pt .home v) []).map (·.due)) == [[0], [400000], [1000000], [2000000]]
#guard (ipTransmissao26.run [] (pt .realEstate 30000000) []).map (·.due) == [600000]
-- 2025: 2 % on the same home of 40 000 000
#guard (ipTransmissao.run [] (pt .home 40000000) []).map (·.due) == [800000]

end AoGlobal.Y2026
