import PtGlobal.Pit
import PtGlobal.FuelDates
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import PtGlobal.FamilyIds

/-!
# PT 2025: Imposto sobre o valor acrescentado (5111); excises not modelled in this pass

Source: Código do IVA, Portal das Finanças (Autoridade Tributária, official), article page `pt/law/civa18.html` (current text); sha256 in `law/SHA256SUMS`.
* art. 18.º 1: "a) Para as importações, transmissões de bens e prestações de serviços constantes da lista I anexa a este diploma, a taxa de 6%"
* "b) ... constantes da lista II ..., a taxa de 13%"


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), PT excise records for the situation on 1 July 2025 (tobacco 4143, alcohol 4141, energy 4142; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `pt/law/tedb_*.json`).
* TEDB PT manufactured tobacco (1.7.2025): 151.88 EUR per 1 000 cigarettes + 1.0 % of the retail selling price, at least 154.46 EUR per 1 000
* TEDB PT still wine (1.7.2025): 0 EUR per hl of product
* TEDB PT ethyl alcohol (1.7.2025): 1602.51 EUR per hl of pure alcohol
* TEDB PT energy products (1.7.2025): unleaded petrol 634.36 EUR per 1 000 l
* TEDB PT energy products (1.7.2025): gas oil used as propellant 504 EUR per 1 000 l
* Heating gasoil, mainland ordinary taxable NC 2710 19 45: Portaria 84/2013 art. 1,
  "é igual a € 330 por 1000 l"; art. 3 effective 28.2.2013, continued in AT Taxas 2026 p.23.
  2025 CO2: Portaria 355-A/2024 arts. 2-4 "67,395 euros/tonelada de CO2" from 1.1.2025;
  CIEC 92-A(1) "Gasóleo (abrange ... gasóleo de aquecimento)" factor 2,474862;
  AT Taxas 2026 p.24 explicitly publishes the 2025 gasoil addition 166,79 EUR/1000l.
  Total 496,79 EUR/1000l. Original URLs, version dates, hashes and conditions:
  owners/PT/HEATING_REVIEW.md. Quantity means litres at 15°C (CIEC 91(1));
  exemptions, other fuel classes, and autonomous regional rates are outside this ordinary mainland rule.
-/

namespace PtGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataStepBp := 100,  -- CIVA art. 23.º n.º 8: "Para determinação da percentagem de dedução, o quociente da fracção é arredondado para a centésima imediatamente superior." (OWN1, 2026-11-29)
    name := "Imposto sobre o valor acrescentado", standard := 2300, reduced := 1300, superReduced := 600, threshold := 0,
    classOf := fun gd => match gd with
      | .food | .water | .books | .newspapers | .medicines | .hotels | .transport => .superReduced
      | .restaurants => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "CIVA art. 18.º n.º 1 a) 6 % (lista I), b) 13 % (lista II), c) 23 %; art. 9.º (isenções)"

/-- CIVA53(1),(3),54,58(2),(4); DL35/2025art10:valid domestic exemption,prior15000/current18750 inclusive,no input deduction;fromJuly2025.
https://info.portaldasfinancas.gov.pt/pt/informacao_fiscal/codigos_tributarios/civa_rep/Pages/artigo-53-o-do-civa.aspx
2026 continuation: AT consolidated CIVA arts. 53, 54, 58, read 2026-11-26,
latest wording DL35/2025; source URLs, dates, quotes and hashes in owners/PT/FIXES.md.
Caller supplies already established effective status throughout represented ordinary domestic
supplies, including registration/election and exclusion conditions. Prior/current turnover
are statutory aggregates. Crossings, new businesses, special supplies and adjustments unpriced. -/
def smallActive (g : CanonGlobal) : Bool :=
  g.entity == .company && TaxKernel.K.«vatSmallEnterprise».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
def smallPrior (g : CanonGlobal) : Int := TaxKernel.K.«vatPreviousYearTurnover».int (g.raw.getObjValD TaxKernel.K.«company».name) (-1)
def smallReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && dateYear? ((g.str? "date").getD "") == some g.year
  && (dayOfYear? g.year ((g.str? "date").getD "")).isSome
  && dateKey ((g.str? "date").getD "") >= 20250701
  && smallPrior g >= 0 && smallPrior g <= 15000
  && g.company.turnover >= 0 && g.company.turnover <= 18750
  && !TaxKernel.K.«vatExemptionWaived».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
  && (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !smallActive g then [vat.businessCharge g.company vatStatute] else
  if !smallReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => 0)
    (eventTag := some .supplies) (bearer := .consumer) (statute := "CIVA53(1),(3),54,58(2),(4); DL35/2025art10:valid domestic exemption,prior15000/current18750 inclusive,no input deduction;fromJuly2025; https://info.portaldasfinancas.gov.pt/pt/informacao_fiscal/codigos_tributarios/civa_rep/Pages/artigo-53-o-do-civa.aspx")]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 3797, perUnitDen := 25000, adValoremBp := 100, minNum := 7723, minDen := 50000, statute := "TEDB PT manufactured tobacco (1.7.2025): 151.88 EUR per 1 000 cigarettes + 1.0 % of the retail selling price, at least 154.46 EUR per 1 000" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB PT still wine (1.7.2025): 0 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 160251, perUnitDen := 10000, onPureAlcohol := true, statute := "TEDB PT ethyl alcohol (1.7.2025): 1602.51 EUR per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 15859, perUnitDen := 25000, statute := "TEDB PT energy products (1.7.2025): unleaded petrol 634.36 EUR per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 63, perUnitDen := 125, statute := "TEDB PT energy products (1.7.2025): gas oil used as propellant 504 EUR per 1 000 l" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 49679, perUnitDen := 100000, statute := "Mainland ordinary heating gasoil NC27101945: Portaria84/2013 art1 ISP330 EUR/1000l + CIEC92-A and Portaria355-A/2024 arts2-4 CO2 166.79 (AT published 2025 amount), total496.79; CIEC91(1) litres at15C" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Imposto sobre o valor acrescentado", id := some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado, covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ businessCharges g
       ++ (if FuelDates.active g then
             excise.charges (g.consumption.filter fun s => s.good != .petrol && s.good != .diesel)
             ++ FuelDates.charges g
           else excise.charges g.consumption) }]

def absent : List Absent :=
  []

def notes : List String := ["PT 5111: Portal das Finanças current text (continental rates)", "PT 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if smallActive g && !smallReady g then
    ["5111 grade C: valid domestic 2025/2026 exemption needs prior turnover<=15000, current<=18750, consistent effective status and ordinary supplies; crossings, new businesses, adjustments and missing required date unpriced"] else []) ++
  (if g.entity == .company && !smallActive g then ["small-business exemption (art. 53.º) not read: no threshold applied"] else [])
  ++ (if !g.consumption.isEmpty then ["continental rates (Açores and Madeira lower) ; lists I and II by category"] else [])
  ++ (if g.consumption.any (fun s => ((s.good == .petrol || s.good == .diesel) && !FuelDates.active g) || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Código dos Impostos Especiais de Consumo (DL 73/2010)) not modelled in this pass"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 PT beer duty (CIEC art. 78, banded by degree Plato) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 PT: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12300 } == 2300
#guard vat.embedded { good := .restaurants, amount := 11300 } == 1300
#guard vat.embedded { good := .food, amount := 10600 } == 600
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 201
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 641
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 634
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 504
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 496

end PtGlobal.Consumption
