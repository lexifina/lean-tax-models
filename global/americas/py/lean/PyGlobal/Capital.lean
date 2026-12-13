import PyGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# PY 2025: capital income and gains of households (1100), stacked on the 1.x model

The 1.x model (vendored unchanged; its statute sources and grades are in its own `results/summary.json`) taxes the
household's `interest`, `dividends`, `rentalIncome` and `capitalGains` (the contract: gains on long-held listed
shares). A global line's **additional** items of exactly those kinds (income items `interest`, `dividend`, `rent`;
disposals of listed shares held over 12 months) are routed into those fields and charged as the 1.x income tax with
them less the 1.x income tax without them (kernel `stackedTax`, DESIGN §6). Gains on real estate, unlisted shares and
short holdings, and other income kinds, need the country's own gains rules: listed as unsupported (not computed).

## Pass 11 (2026-11-21): capital gains of individuals

Ley 6380/2019, IRP (`world/B12-latin-america/py/src/l6380page.txt`): **art. 60** 8 %, **art. 59.1** renta neta = the lesser of
30 % of the price and price less purchase price and selling costs, **art. 53** each category separately, **art. 56** exemptions
(num. 3 movables to G. 20.000.000 a year, num. 9-10 securities through the Bolsa). No main-home exemption.

**Pass 12:** the vendored 1.x model was refreshed after the PIT fix reviewer's MS-1 fix (Ley 6380 art. 56 num. 10: gains on listed shares traded through the Bolsa exempt); the stacked 1.x line now charges them 0, as the statute does.
-/

namespace PyGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

/-- National Paraguay, both2025/2026, Ley6380/2019 (25September2019) art48:
"rentas de fuente paraguaya ... de bienes situados o de derechos utilizados económicamente en la misma".
Art57(1): dividends of entities "residentes o constituidas en el país"; art57(2): interest
paid by persons/entities "residentes en el país"; art57(6): immovable rents, subject to art48.
Art40 includes Paraguayan permanent establishments of foreign entities in domestic IDU.
Existing foreign=true states wholly foreign economic source, not merely foreign payer/address.
Personal-service art48(2)-(3), mixed-use royalties and disposals need their own source facts.
Official https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19, read2026-11-26,
HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Fixed source rule, no indexed amount. Legacy household aggregates retain their source convention. -/
def routedCapital (i : Income) : Bool := i.kind == .interest || i.kind == .dividend || i.kind == .rent

def domesticCapitalInput (g : CanonGlobal) : CanonGlobal :=
  { g with incomes := g.incomes.filter (fun i => !routedCapital i || !i.foreign) }

def capF : Family :=
  { (stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)") with
    run := fun args g prior => (stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)").run args (domesticCapitalInput g) prior }

def territorialNotes (g : CanonGlobal) : List String :=
  when (g.entity != .company && g.incomes.any (fun i => routedCapital i && i.foreign && i.amount != 0))
    "Ley6380/2019 arts40,48,57(1),(2),(6): additional interest/dividends/rent marked wholly foreign economic source are outside the Paraguayan personal capital-income charge. Source classification is supplied, not inferred from payer address; Paraguayan permanent establishments remain domestic. Legacy aggregates, personal services and mixed-use rights need their own source facts. Fixed2025/2026 rule."


/-- One charge per taxable disposal: base = the price, relieved = the taxable gain, due = `tax i d`. -/
def cgtCharges (name : String) (statute : Nat → Disposal → String) (taxable : Disposal → Bool) (gain tax : Nat → Disposal → Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => taxable d).map fun (d, i) =>
    charge .pit name d.proceeds (fun _ => gain i d) (fun _ => tax i d) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := statute i d)

def other3 (d : Disposal) : Bool := d.kind == .deposits || d.kind == .pensionFund

def movable (d : Disposal) : Bool := d.kind == .vehicle || d.kind == .other
/-- Ley6380/2019 art51: "los conyuges son considerados contribuyentes individualmente";
"cada uno debera atribuirse el100% ... de las rentas o ganancias de capital obtenidas de sus bienes propios".
For joint ownership, each reports the attributed share: "la renta en proporcion a lo que le corresponda".
Art56(3): "siempre que la suma de estas en el ano no supere G.20.000.000".
Decreto3184/2019 Annex6 applies art51 irrespective of marital property regime; Annex29 confirms
the annual20m movable-sale exemption. Fixed2025/2026 provisions; art139 indexing omits art56.
Existing disposal.person identifies the individual; amounts already represent that owner's share.
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19, read2026-11-26,
HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c. -/
def movTotal (g : CanonGlobal) (person : Nat) : Int :=
  isum ((g.disposals.filter fun d => movable d && d.person == person).map (·.proceeds))
/-- Ley 6380/2019 art. 56.3: movable sales exempt while their yearly sum does not exceed G. 20.000.000. -/
def movableExemptLimit : Int := 20000000
/-- Ley 6380/2019 art. 59.1: presumed net income 30 % of the sale value (basis points). -/
def presumedGainBp : Int := 3000
/-- Ley 6380/2019 art. 60: IRP rate on capital income and gains 8 % (basis points). -/
def irpCapitalRateBp : Int := 800
/-- Art. 56 num. 9-10: listed shares and listed bonds exempt; num. 3: movables while the year's total is at most
G. 20.000.000. -/
def taxable (g : CanonGlobal) (d : Disposal) : Bool :=
  d.kind == .realEstate || d.kind == .land || d.kind == .home || d.kind == .unlistedShares || d.kind == .business
    || (d.kind == .bonds && !d.listed) || (movable d && decide (movTotal g d.person > movableExemptLimit))
/-- Art. 59.1: the lesser of 30 % of the price and the price less the purchase price and selling costs. -/
def gainOf (d : Disposal) : Int := pos (min (divR .down (presumedGainBp * d.proceeds) BP) (d.proceeds - d.cost - d.costs))
def taxOf (d : Disposal) : Int := divR .down (irpCapitalRateBp * gainOf d) BP

/-- Decreto7047/2022 (10May2022) art1, replacing Decreto3184/2019 Annex31:
"En la enajenación de bienes muebles registrables o no, cuyo costo de adquisición fue deducido
en los términos del numeral3) del artículo64 de la ley o en ejercicios fiscales anteriores a su
entrada en vigencia, la base imponible del IRP constituirá el treinta por ciento(30%) del valor de venta."
Fixed2025/2026 provision; national Paraguay. Official original PDF read2026-11-26:
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+7047-2022.pdf/abf71f71-2cbd-04f3-b44c-a44caee6e547?t=1681411840312
SHA256bf772176d632becf52ec389ef1b996af0a19d0666f5ab25efbfea49e7f82799a.
The true boolean states this particular earlier IRP deduction of acquisition cost, not any business
deduction or a deduction inferred from the historical cost amount. Ordinary art59(1) remains unflagged.
Art56(3)'s individual annual exemption still applies through taxable. -/
def priorCost (g : CanonGlobal) (n : Nat) (d : Disposal) : Bool :=
  -- 2 Dec 2026: Ley 6380/2019 art. 66, last paragraph (held dnit_ley6380_current.html): "En
  -- el caso de bienes inmuebles que hayan sido deducidos conforme a este artículo, no serán deducibles al momento de su
  -- enajenación": the same 30 % of the price (art. 59.1 a) with no cost for a home or other immovable whose purchase
  -- was deducted, as for movables (art. 64 last paragraph, Decreto 7047/2022).
  (movable d || d.kind == .home || d.kind == .realEstate || d.kind == .land) &&
    boolField ((TaxKernel.K.«disposals».arr g.raw).toList.getD n Lean.Json.null) "acquisitionCostPreviouslyDeducted"

def gainFor (g : CanonGlobal) (n : Nat) (d : Disposal) : Int :=
  if priorCost g n d then divR .down (presumedGainBp * pos d.proceeds) BP else gainOf d

def taxFor (g : CanonGlobal) (n : Nat) (d : Disposal) : Int := divR .down (irpCapitalRateBp * gainFor g n d) BP

def priorCostStatute : String :=
  "Decreto7047/2022 art1 replacing Decreto3184/2019 Annex31: acquisition cost previously deducted under Ley6380 art64(3) or pre-law fiscal years,30% of sale value; no second acquisition-cost or selling-expense offset against this prescribed base. Ley6380 arts51,56(3),60: individual annual movable-sale exemption remains,8% IRP. Primary fixed rule for2025/2026."

/-- 2 Dec 2026. Ley 6380/2019 (held
exchange/law/PY/dnit_ley6380_current.html) art. 57 num. 9: capital income includes "La incorporación gratuita al
patrimonio del contribuyente, de bienes muebles e inmuebles situados en el Paraguay"; art. 58: imputed "en el ejercicio
fiscal en que se obtengan o generen, cuando se trate de dinero" (other property: when the recipient sells it); art. 60:
8 %. Decreto 3184/2019 Anexo art. 39 (quoted in the reports, DNIT PDF p. 18): "Cuando la incorporación gratuita al
patrimonio sea en dinero, la base imponible constituirá el monto total de lo percibido". Computed for a gift of money
(no `assetKind`, or cash / deposits) from an unrelated person; gifts between relatives and inheritances are left as
before (their exemptions were not read). -/
def cashGiftCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.transfers.zipIdx.filterMap fun (t, i) =>
    let kind := ((((TaxKernel.K.«transfers».arr g.raw).toList.getD i Lean.Json.null).getObjValAs? String "assetKind").toOption.getD "")
    if t.kind == .gift && t.relation == .unrelated && ["", "cash", "deposits"].contains kind && t.statutoryValue > 0 then
      some (flatCharge .pit "IRP: incorporación gratuita de dinero al patrimonio (8 %)" (divR .down (irpCapitalRateBp * t.statutoryValue) BP)
        (event := s!"gift {i + 1}") (statute := "Ley 6380/2019 arts. 57 num. 9, 58, 60; Decreto 3184/2019 Anexo art. 39")
        (base := t.statutoryValue))
    else none

def cgF : Family :=
  { name := "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)", covers := [.pit],
    run := fun _ g _ => cashGiftCharges g ++ cgtCharges "IRP: rentas y ganancias del capital (8 %)" (fun n d => if priorCost g n d then priorCostStatute else "Ley 6380/2019 IRP art. 60: \"La tasa aplicable para las rentas y ganancias del capital será del 8% (ocho por ciento)\"; art. 59.1: \"la Renta Neta constituirá la que resulte menor entre: El 30% (treinta por ciento) del valor de venta; o b) La diferencia entre el precio de venta y el precio de compra del bien más los gastos de venta\"; art. 56 num. 3 (movables to G. 20.000.000 a year), num. 9-10 (securities traded through the Bolsas de Valores)") (taxable g) (gainFor g) (taxFor g) g }

/-- National IRP, both2025/2026. Ley6380/2019 (25September2019) art57(4):
"Las regalias percibidas o las provenientes de los derechos utilizados en el Paraguay";
art59(3): "El monto total percibido en concepto de regalias";
art60: "La tasa ... sera del8% (ocho por ciento)". Art53 separates capital from services.
Official act https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19, read2026-11-26,
HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Decreto3184/2019 Annex19: mixed domestic/foreign exploitation requires its own source facts;
the existing foreign=false income category denotes wholly domestic source. No mixed-use share inferred.
Art61 and Annex46: final tax burden, not an additional balance after earlier withholding. -/
def royaltyF : Family :=
  { name := "1100 IRP domestic royalties", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.incomes.zipIdx.filter fun (i, _) => i.kind == .royalty && !i.foreign && i.amount > 0).map fun (i, n) =>
        charge .pit "IRP: domestic royalties (8%)" i.amount id (fun a => divR .halfUp (irpCapitalRateBp * pos a) BP)
          (event := s!"income {n + 1} (royalty)")
          (statute := "Ley6380/2019 arts48,49,53,57(4),59(3),60,61: resident individual, domestic rights, full gross royalty at8%; separate from personal-service threshold; Decreto3184/2019 Annex46 final withholding. Fixed2025/2026 rule.") }

def royaltyNotes (g : CanonGlobal) : List String :=
  when (g.entity != .company && g.incomes.any (fun i => i.kind == .royalty && i.amount > 0 && !i.foreign))
    "IRP domestic royalties: resident individual's personal capital income, gross amount for rights used domestically; tax is total final burden, not a remaining payment after withholding. Mixed domestic/foreign exploitation under Decreto3184 Annex19 needs separate source facts."
  ++ when (g.entity != .company && g.incomes.any (fun i => i.kind == .royalty && i.amount > 0 && i.foreign))
    "IRP royalties marked foreign: not computed; a foreign-income boolean does not establish partial domestic exploitation under Decreto3184 Annex19/43. No general exemption or mixed-use base is inferred."

def families : List Family := [capF, cgF, royaltyF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := territorialNotes g ++ royaltyNotes g ++ (if g.entity == .company then [] else
  when (g.disposals.any fun d => taxable g d) "IRP gains: each disposal on its own (art. 53: separate by category; losses not offset here); option b) of art. 59.1 assumes documented purchase price"
  ++ when (g.disposals.any isLongListed) "listed shares held over 12 months are routed into the 1.x `capitalGains`, which the 1.x model exempts (art. 56 num. 10; 1.x fix MS-1, vendored copy refreshed in pass 12)"
  ++ when (g.disposals.any fun d => d.kind == .home && d.mainHome) "no main-home exemption in Ley 6380 (the home is taxed like other real estate)")
  ++ when (g.entity != .company && g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent && i.kind != .royalty && i.kind != .selfEmployment && i.kind != .services && i.kind != .wages) "additional income items other than interest, dividends, rent and domestic royalties: not taxed by this family"
  ++ when (g.entity != .company && (g.disposals.any isLongListed || g.incomes.any fun i => routedCapital i && !i.foreign)) "additional capital income is routed into the 1.x household totals and taxed as the 1.x model taxes them (its conventions: split between adults, long-held listed shares)"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)" args c []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
-- min(30 % x 1,000,000,000, 500,000,000) = 300,000,000; 8 % = 24,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf { kind := .realEstate, proceeds := 1000000000, cost := 500000000 } == 24000000
-- min(300,000,000, 100,000,000) = 100,000,000 -> 8,000,000
#guard taxOf { kind := .realEstate, proceeds := 1000000000, cost := 900000000 } == 8000000
#guard taxable { id := "g", household := { id := "g" }, disposals := [{ kind := .vehicle, proceeds := 15000000, cost := 0 }] } { kind := .vehicle, proceeds := 15000000, cost := 0 } == false
#guard taxable { id := "g", household := { id := "g" } } { kind := .listedShares, proceeds := 1, cost := 0 } == false

end PyGlobal.Capital
