import RoGlobal.Pit
import TaxKernel.Global2

/-!
# RO 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (taxe notariale / impozit pe transferul proprietăților (Codul fiscal art. 111: 1 %/3 % on the seller)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Codul fiscal Titlul IX (impozitul pe clădiri, București)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)

* **4400 not levied (cited)**: PwC Worldwide Tax Summaries, Romania, Corporate - Other taxes, accessed 2025-06-17 (archived copy): property transfer tax: none; notary fees only (PwC WWTS Corporate - Other taxes, 2025-06-17 (archived copy))

* **4100 Recurrent property tax (incomplete)**: Codul fiscal Titlul IX (impozitul pe clădiri, București): impozit pe clădiri / teren set by the local council (Codul fiscal art. 457-465 ranges); București rates not read ((PwC WWTS 2025 captures on disk))


## 4100 Impozit pe clădiri rezidențiale, persoane fizice (rate as input) (incomplete)
Source: Codul fiscal (Legea 227/2015) art. 457 (0,08-0,2 % of the taxable value of residential buildings of individuals).
* rate as input: localRates.propertyTax {rate, source, date, municipality}; no rate given: incomplete note per item


## 4100 Impozit pe clădiri rezidențiale (local-tax framework pass, framework (local rate input))
Source: EC Taxes in Europe Database (TEDB), tax 497, situation 01/01/2025 (rest-api/tax/rate and legalBase, harvested 2026-11-21).
* rate: 'For residential buildings: 0.08-0.2% from the taxable value of the building. For non-residential buildings: from 0.2% to 1.3%'
* worked case: home with taxable value 250 000 RON, example rate 0,1 %: 250 RON
-/

namespace RoGlobal.Property
open TaxKernel TaxKernel.Global

/-- A case entity from its JSON (local-tax framework pass guards). -/
def lfwG (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

/-- Impozit pe clădiri rezidențiale (kernel 2.8.0 `LocalTax`, local-tax framework pass). -/
def lfw4100P0 : LocalTax :=
  { key := "propertyTax",   name := "Impozit pe clădiri rezidențiale",   base := .assets [.home, .realEstate],   unit := .percent,   minNum := 8,   minDen := 100,   maxNum := 2,   maxDen := 10,   statute := "Codul fiscal art. 457 alin. (1) (0,08-0,2 % of the taxable value of residential buildings)" }

/-- 2025 fix (FIXES_2025 ro /): impozitul special pe bunurile imobile și mobile de valoare
mare, Codul fiscal Titlul X^1 (Legea 296/2023 art. III pct. 65, from 1.1.2024; OUG 43/2024), in force in 2025
(Codul fiscal captures 2.5.2025 and 25.11.2025). Art. 500^1 (1) a), art. 500^2 a): natural
persons owning on 31 December of the previous year a residential building whose art. 457 taxable value exceeds
2 500 000 lei: 0,3 % of the excess; (1) b), art. 500^2 b): natural and legal persons owning a car registered in
Romania whose acquisition value exceeds 375 000 lei: 0,3 % of the excess, for 5 years from the fiscal year of handover.
State budget (art. 500^3 (4)). OECD: 4100 for the buildings (gross recurrent tax on immovable property, not a net
wealth tax: the 4200 'not levied' entry stands) and 5200 for the cars. The asset's `assessed` value stands for the
art. 457 value (else its value); the year of first registration stands for the handover year. -/
def hvBase (a : Asset) : Int := if a.assessed ≥ 0 then a.assessed else a.value
def hvBuilding (b : Int) : Int := divR .down (3 * pos (b - 2500000)) 1000
def hvCar (v : Int) : Int := divR .down (3 * pos (v - 375000)) 1000

def hvF : Family :=
  { name := "4100 Impozitul special pe bunurile de valoare mare", covers := [.propertyRecurrent, .useOfGoods],
    run := fun _ g _ =>
      (if g.entity == .company then [] else
        (g.assets.zipIdx.filter (fun (a, _) => a.kind == .home && 2500000 < hvBase a)).map fun (a, i) =>
          charge .propertyRecurrent "Impozitul special pe bunurile de valoare mare (clădiri rezidențiale)" (hvBase a) id hvBuilding
            (event := s!"asset {i + 1}") (statute := "Codul fiscal art. 500^1 (1) a), art. 500^2 a): 0,3 % of the art. 457 taxable value above 2 500 000 lei"))
      ++ ((g.vehicles.zipIdx.filter (fun (v, _) => v.kind == "car" && 375000 < v.value && 0 < v.firstRegYear
            && v.firstRegYear ≤ g.year && g.year ≤ v.firstRegYear + 4)).map fun (v, i) =>
          charge .useOfGoods "Impozitul special pe bunurile de valoare mare (autoturisme)" v.value id hvCar
            (event := s!"vehicle {i + 1}") (statute := "Codul fiscal art. 500^1 (1) b), art. 500^2 b): 0,3 % of the acquisition value above 375 000 lei, 5 years from handover")) }

def hvNotes (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home && 2500000 < hvBase a && a.assessed < 0) then ["impozitul special (Titlul X^1): the market value stands for the art. 457 taxable value (no `assessed` value given)"] else [])
  ++ (if g.vehicles.any (fun v => v.kind == "car" && 375000 < v.value) then ["impozitul special (Titlul X^1) on cars: the year of first registration stands for the handover year (5 fiscal years)"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Impozit pe clădiri rezidențiale (local rate input, framework pass)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       lfw4100P0.charges g },
   hvF]

def absent : List Absent :=
  [{ oecd := .transactions, why := "property transfer tax: none; notary fees only" }]

def notes : List String := ["RO 4100 local-tax framework pass: Impozit pe clădiri rezidențiale (framework (local rate input), B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  hvNotes g ++
  lfw4100P0.unknown g

#guard ((lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.1,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).map (·.due)) == [250]
#guard (lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.5,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).isEmpty && (lfw4100P0.unknown (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.5,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).length == 1
#guard (lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}]}")).isEmpty

-- 2025 fix guards: 0,3 % above 2 500 000 lei and 375 000 lei
#guard hvBuilding 3000000 == 1500
#guard hvBuilding 2500000 == 0
#guard hvCar 500000 == 375
#guard hvCar 375000 == 0
#guard ((hvF.run [] (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":3000000}]}") []).map (·.due)) == [1500]

end RoGlobal.Property
