import TaxKernel.Global2.Customs
import TlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Timor-Leste 2025: services tax (5126), excise (5121); no VAT (cited)

Sources (official Jornal da República PDFs on the build server, `world/B03-asia-east-se/tl/law/`, sha256 in `law/SOURCES.tsv`):
* **Lei n.º 8/2008 (Lei Tributária)**, JR Série I N.º 26 of 30 June 2008: **art. 5.º** "O imposto sobre serviços incide sobre
  a remuneração bruta … pela prestação de serviços especificados … às taxas estipuladas no Anexo I"; **Anexo I**: monthly
  turnover under US$ 500: 0 %; "igual ou superior a US$ 500: 5%". **Anexo III** imposto sobre vendas: imports 2,5 %;
  "venda de bens tributáveis ou prestação de serviços tributáveis em Timor-Leste: 0%". **Anexo II** excise: "Álcool etílico
  … e outras bebidas alcoólicas US$ 8,90 por litro"; "Gasolina, gasóleo … US$ 0,06 por litro".
* **Lei n.º 8/2024 (Orçamento Geral do Estado para 2025), art. 3.º n.º 4**: "Em 2025, a taxa de imposto seletivo de consumo
  aplicável: a) … bebidas não alcoólicas [sweetened], posição pautal 2202, é de US$ 3 por litro; b) À cerveja de malte com
  teor de álcool inferior a 4,5% … US$ 2,70 por litro; c) À cerveja de malte com outros teores … US$ 4,50 por litro; d) Ao
  vinho … US$ 4,50 por litro; e) Ao tabaco … US$ 50 por quilograma".
Specified services (hotel, restaurant and bar, telecommunications: art. 4.º definitions, not quoted here) are taken as the
basket's `hotels`, `restaurants` and `communication`, by providers above US$ 500 a month. Import sales tax (not modelled)
uses the customs value plus applicable import duty and excise under Lei 8/2008 art. 15.º(2)(a), not basket spending.
-/

namespace TlGlobal.Consumption
open TaxKernel TaxKernel.Global

def petroleumRate (good : Good) (name : String) : ExciseRate :=
  { good := good, name := name, perUnitNum := 6, perUnitDen := 100,
    statute := "Lei 8/2008 Anexo II (US$ 0,06 por litro)" }

def excise : Excise :=
  { rates := [
      { good := .wine, name := "Imposto seletivo de consumo (vinho)", perUnitNum := 450, perUnitDen := 100, statute := "Lei 8/2024 (OGE 2025) art. 3.º n.º 4 d) (US$ 4,50 por litro)" },
      { good := .nonAlcoholic, name := "Imposto seletivo de consumo (bebidas não alcoólicas)", perUnitNum := 3, statute := "Lei 8/2024 (OGE 2025) art. 3.º n.º 4 a) (US$ 3 por litro)" },
      { good := .spirits, name := "Imposto seletivo de consumo (bebidas alcoólicas)", perUnitNum := 890, perUnitDen := 100, statute := "Lei 8/2008 Anexo II (US$ 8,90 por litro)" },
      petroleumRate .petrol "Imposto seletivo de consumo (gasolina)",
      petroleumRate .diesel "Imposto seletivo de consumo (gasóleo)" ] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- Lei 8/2008 Anexo I b): services-tax rate 5 % in basis points. -/
def servicesRateBp : Int := 500

def servicesTax (xs : List Spend) : List Charge :=
  (xs.filter fun s => s.good == .hotels || s.good == .restaurants || s.good == .communication).map fun s =>
    charge .goodsOther "Imposto sobre serviços" s.amount id (fun x => divR .down (pos x * servicesRateBp) BP) (event := s.good.name)
      (bearer := .consumer) (statute := "Lei 8/2008 art. 5.º, Anexo I b) (5 %; turnover ≥ US$ 500 a month)")

/-- Lei 8/2024 art. 3.º n.º 4 b), c): beer below 4,5 % alcohol US$ 2,70 per litre, other beer US$ 4,50. -/
def beerPerL (abvBp : Int) : Int := if abvBp < 450 then 270 else 450

def beerCharge (spend : Spend) (perL : Int) : Charge :=
  charge .excise "Imposto seletivo de consumo (cerveja)" spend.quantity id
    (fun quantity => divR .down (quantity * perL) 100000) (event := "beer") (bearer := .consumer)
    (statute := "Lei 8/2024 (OGE 2025) art. 3.º n.º 4 b)-c)")

def isHeading (heading : String) (customs : CustomsX) : Bool :=
  (customs.hsRaw.code?).any (hsCovers heading)

def smokingArticleHeading (customs : CustomsX) : Bool :=
  isHeading "9613" customs || isHeading "9614" customs

def smokingArticlesUnsupported (g : CanonGlobal) : List String :=
  let unpriced (item : Lean.Json) :=
    smokingArticleHeading (CustomsX.ofJson item) && !TaxKernel.K.«exciseExempt».bool item false
  if (TaxKernel.K.«consumption».arr g.raw).any unpriced ||
      (TaxKernel.K.«customsEntries».arr g.raw).any (fun entry => (TaxKernel.K.«items».arr entry).any unpriced) then
    ["Excise for headings 9613 and 9614 is unpriced: verify the covered article, chargeable event and statutory value"]
  else []

def outsideDrinkHeading (customs : CustomsX) : Bool :=
  isHeading "2009" customs || isHeading "2201" customs

def drinkGood (spend : Spend) : Bool :=
  [.wine, .spirits, .beer, .nonAlcoholic, .other].contains spend.good

def fermentedDrink (spend : Spend) (customs : CustomsX) : Bool :=
  drinkGood spend &&
    (customs.hsRaw.code?).any (fun hs => ["2204", "2205", "2206"].any (fun heading => hsCovers heading hs))

def spiritsHeading (spend : Spend) (customs : CustomsX) : Bool :=
  drinkGood spend && (isHeading "220710" customs || isHeading "2208" customs)

def beerHeadingRate (spend : Spend) (customs : CustomsX) : Option Int :=
  if !drinkGood spend then none else do
    let hs ← customs.hsRaw.code?
    if hsCovers "22030010" hs then some 270
    else if hsCovers "22030020" hs then some 450 else none

def beerRates (g : CanonGlobal) : List (Spend × Option Int) :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionC g).zipIdx.filterMap fun ((spend, _, customs), index) =>
    let headingRate := beerHeadingRate spend customs
    let input := raw.getD index Lean.Json.null
    if (spend.good != .beer && headingRate.isNone) || fermentedDrink spend customs || spiritsHeading spend customs ||
        smokingArticleHeading customs ||
        (headingRate.isSome && TaxKernel.K.«exciseExempt».bool input false) then none else
      let strengthRate := beerPerL spend.abvBp
      let perL := match headingRate with
        | none => some strengthRate
        | some headingRate =>
          match input.getObjVal? TaxKernel.K.«abvBp».name with
          | .ok (.num _) => if strengthRate == headingRate then some headingRate else none
          | _ => some headingRate
      some (spend, perL)

def beerUnsupported (g : CanonGlobal) : List String :=
  if (beerRates g).any (fun (spend, perL) => perL.isNone && decide (0 < spend.quantity || 0 < spend.amount)) then
    ["Malt beer excise is unpriced where the stated alcohol strength conflicts with tariff subheading 2203.00.10 or 2203.00.20"]
  else []

def petroleumSubheading (customs : CustomsX) : Bool :=
  isHeading "271012" customs || isHeading "271019" customs

def namedFuel (spend : Spend) : Bool :=
  spend.good == .petrol || spend.good == .diesel

def unresolvedPetroleum (spend : Spend) (customs : CustomsX) : Bool :=
  !petroleumSubheading customs &&
    ((namedFuel spend && (customs.hsRaw.code?).isSome) || spend.good == .heatingOil ||
      (spend.good == .other && isHeading "2710" customs))

def otherPetroleumCharges (g : CanonGlobal) : List Charge :=
  let name := "Imposto seletivo de consumo (outros derivados de petróleo)"
  let rates : Excise := { rates := [petroleumRate .other name, petroleumRate .heatingOil name] }
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  rates.charges ((consumptionC g).zipIdx.filterMap fun ((spend, _, customs), index) =>
    if (spend.good == .other || spend.good == .heatingOil) && petroleumSubheading customs &&
        decide (0 < spend.quantity) && !TaxKernel.K.«exciseExempt».bool (raw.getD index Lean.Json.null) false then
      some spend else none)

def petroleumUnsupported (g : CanonGlobal) : List String :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (if (consumptionC g).any (fun (spend, _, customs) =>
      unresolvedPetroleum spend customs && decide (0 < spend.amount || 0 < spend.quantity)) then
    ["Petroleum excise is unpriced outside supported subheadings 2710.12 and 2710.19"] else []) ++
  (if (consumptionC g).zipIdx.any (fun ((spend, _, customs), index) =>
      (namedFuel spend || spend.good == .other || spend.good == .heatingOil) && petroleumSubheading customs &&
      decide (0 < spend.amount && spend.quantity ≤ 0) &&
      !TaxKernel.K.«exciseExempt».bool (raw.getD index Lean.Json.null) false) then
    ["Petroleum excise requires litres for items classified as 2710.12 or 2710.19"] else [])

def exciseBasket (g : CanonGlobal) : List Spend :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionC g).zipIdx.filterMap fun ((spend, _, customs), index) =>
    let exempt := TaxKernel.K.«exciseExempt».bool (raw.getD index Lean.Json.null) false
    if smokingArticleHeading customs then none
    else if fermentedDrink spend customs then
      if exempt then none else some { spend with good := .wine }
    else if spiritsHeading spend customs then
      if exempt then none else some { spend with good := .spirits }
    else if (beerHeadingRate spend customs).isSome then none
    else if (spend.good == .other || spend.good == .nonAlcoholic) && isHeading "2202" customs then
      if exempt || (spend.good == .other && decide (spend.quantity ≤ 0)) then none
      else some { spend with good := .nonAlcoholic }
    else if (spend.good == .nonAlcoholic && outsideDrinkHeading customs) ||
      (spend.good == .spirits && isHeading "220720" customs) || unresolvedPetroleum spend customs ||
      (namedFuel spend && petroleumSubheading customs && exempt) then none
    else some spend

def tobaccoGood (spend : Spend) : Bool :=
  spend.good == .cigarettes || spend.good == .tobaccoOther

def taxableTobacco (spend : Spend) (customs : CustomsX) : Bool :=
  ((tobaccoGood spend || spend.good == .other) &&
    (customs.hsRaw.code?).any (fun hs => ["2401", "2402", "2403"].any (fun heading => hsCovers heading hs))) ||
    (spend.good == .cigarettes && (customs.hsRaw == TaxKernel.Global.HsIn.absent))

def tobaccoBasket (g : CanonGlobal) : List (Spend × SpendX × CustomsX) :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionC g).zipIdx.filterMap fun (line, index) =>
    let (spend, _, customs) := line
    if !(customs.hsRaw == TaxKernel.Global.HsIn.absent) && taxableTobacco spend customs &&
      TaxKernel.K.«exciseExempt».bool (raw.getD index Lean.Json.null) false then none else some line

def tobaccoCharges (g : CanonGlobal) : List Charge :=
  (tobaccoBasket g).filterMap fun (spend, extra, customs) =>
    if taxableTobacco spend customs && decide (0 < extra.massG) then
      let tobacco := charge .excise "Imposto seletivo de consumo (tabaco)" extra.massG id
        (fun grams => divR .down (grams * 50) 1000) (event := "tobacco") (bearer := .consumer)
        (statute := "Art. 3.º n.º 4 e), Lei 8/2024 e Lei 8/2025 (Lei 8/2026)")
      if tobacco.due == 0 then none else some tobacco
    else none

def tobaccoUnsupported (g : CanonGlobal) : List String :=
  let basket := tobaccoBasket g
  (if basket.any (fun (spend, extra, customs) => taxableTobacco spend customs &&
    decide (extra.massG < 0 && (0 < spend.amount || 0 < spend.quantity))) then
    ["Tobacco excise requires measured massG in grams; quantity in sticks is not a weight"] else []) ++
  (if basket.any (fun (spend, extra, customs) => tobaccoGood spend && !taxableTobacco spend customs &&
    decide (0 < spend.amount || 0 < spend.quantity || 0 < extra.massG)) then
    ["Tobacco excise not modelled for items without a supported tariff classification (24.01–24.03)"] else [])

def families : List Family :=
  [{ name := "5126 imposto sobre serviços, 5121 imposto seletivo de consumo", covers := [.excise, .goodsOther],
     run := fun _ g _ =>
       let basket := exciseBasket g
       excise.charges basket
       ++ servicesTax g.consumption
       ++ (beerRates g).filterMap (fun (spend, perL) => perL.map (beerCharge spend))
       ++ tobaccoCharges g
       ++ otherPetroleumCharges g }]

def absent : List Absent :=
  [{ oecd := .vat, why := "Lei 8/2008 Anexo III b): no VAT; the sales tax on domestic sales of goods and services is 0 % (imports 2,5 %); a VAT law was in consultation in 2026" }]

def notes : List String := ["TL 5121/5126: Lei 8/2008 Anexos I-III, Lei 8/2024 (OGE 2025) art. 3.º n.º 4"]

def importSalesUnsupported (g : CanonGlobal) : List String :=
  if (TaxKernel.K.«customsEntries».arr g.raw).any (fun entry => !(TaxKernel.K.«items».arr entry).isEmpty) then
    ["Import sales tax is not calculated: verify a taxable import, customs value, applicable import duty and excise, and any sales-tax relief"]
  else []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  tobaccoUnsupported g
  ++ beerUnsupported g
  ++ petroleumUnsupported g
  ++ smokingArticlesUnsupported g
  ++ (if (consumptionC g).any (fun (spend, _, customs) =>
      spend.good == .nonAlcoholic && !(outsideDrinkHeading customs || isHeading "2202" customs ||
        fermentedDrink spend customs || spiritsHeading spend customs)) then
        ["the 22.02 excise is estimated for non-alcoholic drinks without a supported tariff classification; 20.09 juice and 22.01 water are excluded"] else [])
  ++ importSalesUnsupported g
  ++ (if (exciseBasket g).any (fun spend =>
      spend.good == .spirits || spend.good == .petrol || spend.good == .diesel) then
        ["spirits and fuel rates are the 2008 Anexo II; amendments by Leis 12/2016, 5/2019, 17/2023 to these two rows were not found but not fully read"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .wine, amount := 20, quantity := 2000 } == 9
#guard excise.duty { good := .spirits, amount := 30, quantity := 1000, abvBp := 4000 } == 8
#guard (beerCharge { good := .beer, amount := 50, quantity := 10000 } (beerPerL 400)).due == 27
#guard (beerCharge { good := .beer, amount := 50, quantity := 10000 } (beerPerL 500)).due == 45
#guard (servicesTax [{ good := .restaurants, amount := 1000 }]).map (·.due) == [50]

/- hand arithmetic (quantity in millilitres): spirits 1,234 L x US$ 8.90 = 10,982.6 -> 10,982; petrol 1,234 L x 0.06 = 74.04 -> 74;
   diesel 2,345 L x 0.06 = 140.7 -> 140; services 5 % x 12,340 = 617 -/
-- provenance: statute (exchange/law/TL/consolidated.pdf, Jornal da República I-33-B 27 Aug 2019, Lei 8/2008 republished, sha256 ab1cc7e9... Anexo II "2207, 2208 Álcool etílico ... US$ 8,90 por litro", "2710 Gasolina, gasóleo e outros derivados de petróleo US$ 0,06 por litro"; Anexo I 1 b) "igual ou superior a US$ 500: 5%")
#guard excise.duty { good := .spirits, amount := 30, quantity := 1234000, abvBp := 4000 } == 10982
#guard excise.duty { good := .petrol, amount := 30, quantity := 1234000 } == 74
#guard excise.duty { good := .diesel, amount := 30, quantity := 2345000 } == 140
#guard (servicesTax [{ good := .hotels, amount := 12340 }]).map (·.due) == [617]
#guard (servicesTax [{ good := .communication, amount := 12340 }]).map (·.due) == [617]
end TlGlobal.Consumption
