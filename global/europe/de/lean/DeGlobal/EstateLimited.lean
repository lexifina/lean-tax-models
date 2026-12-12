import DeGlobal.AssessedEstate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Optional ordinary §16 assessment for expressly classified limited liability.
ErbStG §§2(1) Nr.3,10(1),(5) Nr.3,13d(1),16(1) Nr.1,(2),19.
https://www.gesetze-im-internet.de/erbstg_1974/__2.html
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__13d.html
https://www.gesetze-im-internet.de/erbstg_1974/__16.html
Historical §16 and §10 text read in the official ErbStH2020. Domestic property,
foreign property and earlier foreign acquisitions are stated valuations. The
classification of liability is supplied. Special support allowances under §17
and foreign credits are separate, not assumed absent in a complete estate.
-/
namespace DeGlobal.EstateLimited
open TaxKernel TaxKernel.Global Lean

def foreignHistory (r : Json) : Int :=
  isum ((TaxKernel.K.«priorForeignGifts».arr r).toList.filter
    (fun p => TaxKernel.K.«yearsBefore».int p 11 <= 10) |>.map (fun p => pos (TaxKernel.K.«value».int p)))

def allowance (r : Json) : Int :=
  let foreign := pos (TaxKernel.K.«foreignPropertyValue».int r) + foreignHistory r
  let total := pos (TaxKernel.K.«domesticPropertyValue».int r) + foreign
  if total == 0 then 0 else 500000 - divR .down (500000 * foreign) total

def taxable (raw r : Json) : Int :=
  let domestic := pos (TaxKernel.K.«domesticPropertyValue».int r)
  let value := if TaxKernel.K.«qualifiedDomesticResidentialProperty».bool r false then
                 divR .down (domestic * 90) 100 else domestic
  let costs := if TaxKernel.K.«deEstateLawYear».int raw 2025 == 2020 then 10300 else 15000
  toMultiple .down 100 (pos (value - costs - allowance r))

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && TaxKernel.K.«deEstateLimitedFacts».bool g.raw false &&
  (TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2020 || TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2025) &&
  !g.transfers.isEmpty && g.transfers.all (fun t => t.kind == .inheritance && t.relation == .spouse) &&
  (TaxKernel.K.«transfers».arr g.raw).all (fun r =>
    TaxKernel.K.«deTaxLiability».str r == "limited2" && TaxKernel.K.«acquisitionScope».str r == "ordinary16" &&
    TaxKernel.K.«domesticPropertyValue».int r 0 > 0 && TaxKernel.K.«foreignPropertyValue».int r 0 >= 0)

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (_,k) =>
    let r := (TaxKernel.K.«transfers».arr g.raw).getD k Json.null
    charge .estate "Erbschaftsteuer" (pos (TaxKernel.K.«domesticPropertyValue».int r))
      (fun _ => taxable g.raw r) (AssessedEstate.tax 1)
      (event := s!"inheritance {k+1}")
      (statute := s!"ErbStG §§2(1) Nr.3,10(1),(5) Nr.3,13d(1),16(1) Nr.1,(2),19; legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; stated domestic/foreign values and prior foreign acquisitions; ordinary §16 assessment before §17 support and foreign credits")

end DeGlobal.EstateLimited
