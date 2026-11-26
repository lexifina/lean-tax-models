import RoGlobal.Property
import TaxKernel.Global2

/-! RO2026 high-value residential buildings and registered cars.
Read held official Portal Legislativ consolidated FiscalCode art.500^1,500^2 and500^3;
art.500^2 a/b amended by Legea239/15Dec2025 art.XII pct.51, effective1Jan2026:
0.9% of residential taxable value above2500000lei, and acquisition value above375000lei
for cars for5 fiscal years from handover. Full-year tax under500^3(1).
Existing assessed/value and first-registration/handover proxies are retained and flagged.
-/
namespace RoGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def hvBase (a : Asset) : Int := if a.assessed ≥ 0 then a.assessed else a.value
def hvBuilding (b : Int) : Int := divR .down (9 * pos (b - 2500000)) 1000
def hvCar (v : Int) : Int := divR .down (9 * pos (v - 375000)) 1000

def hvF : Family :=
  { name := "4100 Impozitul special pe bunurile de valoare mare", covers := [.propertyRecurrent, .useOfGoods],
    run := fun _ g _ =>
      (if g.entity == .company then [] else
        (g.assets.zipIdx.filter (fun (a, _) => a.kind == .home && 2500000 < hvBase a)).map fun (a, i) =>
          charge .propertyRecurrent "Impozitul special pe bunurile de valoare mare (clădiri rezidențiale)" (hvBase a) id hvBuilding
            (event := s!"asset {i + 1}") (statute := "Legea239/2025 art.XII pct.51, effective1Jan2026; Codul fiscal art. 500^1 (1) a), art. 500^2 a): 0,9 % of the art. 457 taxable value above 2 500 000 lei"))
      ++ ((g.vehicles.zipIdx.filter (fun (v, _) => v.kind == "car" && 375000 < v.value && 0 < v.firstRegYear
            && v.firstRegYear ≤ g.year && g.year ≤ v.firstRegYear + 4)).map fun (v, i) =>
          charge .useOfGoods "Impozitul special pe bunurile de valoare mare (autoturisme)" v.value id hvCar
            (event := s!"vehicle {i + 1}") (statute := "Legea239/2025 art.XII pct.51, effective1Jan2026; Codul fiscal art. 500^1 (1) b), art. 500^2 b): 0,9 % of the acquisition value above 375 000 lei, 5 years from handover")) }

#guard hvBuilding 3000000 == 4500
#guard hvBuilding 2500000 == 0
#guard hvCar 500000 == 1125
#guard hvCar 375000 == 0
end RoGlobal.Y2026.Property
