import SkGlobal.Sub
import SkGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Slovakia 2025: daň z pridanej hodnoty (5111), spotrebná daň z minerálneho oleja (5121)

Sources: Slov-Lex (official), static consolidations in force from 1 January 2025: zákon 222/2004 Z. z. o DPH
(`sk/law/dph_20250101.html`), zákon 98/2004 Z. z. o spotrebnej dani z minerálneho oleja
(`sk/law/akciza_mineral_20250101.html`); sha256 in `law/SHA256SUMS`.
* **§ 27 (1)**: "Základná sadzba dane na tovary a služby je 23 % zo základu dane"; (2) "Znížená sadzba dane 19 %" for
  goods in príloha č. 7 bod 1 and services in príloha č. 7a bod 1; (3) "Znížená sadzba dane 5 %" for príloha č. 7 body
  2 a 3, príloha č. 7a bod 2. The annexes are not in the consolidation file read: the reduced classes are not assigned.
* **§ 4 (1)**: registration when turnover "presiahla 50 000 eur".
* **Zákon 98/2004 § 7 (1)**: "a) motorový benzín ... 2710 12 41, 2710 12 45, 2710 12 49 514 eur/1 000 l"; "d) plynový
  olej ... 368 eur/1 000 l".

## FT review (2026-11-21, third pass): heating oil
Slov-Lex znenie od 1. 1. 2025 (`sk/law/akciza_mineral_20250101.txt`; the rate section is printed there as **§ 6 (1)**,
the model's citations say § 7 (1)): "d) plynový olej kódu kombinovanej nomenklatúry 2710 19 43, 2710 19 46,
2710 19 47, 2710 19 48, 2710 20 11, 2710 20 16 a 2710 20 19 368 eur/1 000 l"; "e) vykurovací olej kódu kombinovanej
nomenklatúry 2710 19 62, 2710 19 66, 2710 19 67, 2710 20 32, 2710 20 38 a 2710 20 90 111,50 eura/1 000 kg". Gas oil
used as "palivo" (fuel for producing heat, § 3 (5)) has no rate of its own and no exemption (§ 10 (1) lists none for
heating; § 15 refunds only to tax warehouses and licensed user undertakings). The household's `heatingOil` (light
heating oil, gas oil by the kernel's reading) therefore bears the d) rate; heavy fuel oils of the e) codes (per kg) are
listed, not computed.


## 5121 Spotrebné dane z tabaku, liehu, piva, vína (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), SK excise records for the situation on 1 July 2025 (tobacco 4149, alcohol 4147; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `sk/law/tedb_*.json`).
* TEDB SK manufactured tobacco (1.7.2025): 91.3 EUR per 1 000 cigarettes + 25.0 % of the retail selling price, at least 148 EUR per 1 000
* TEDB SK beer (1.7.2025): 3.587 EUR per hl and % vol (= per litre of pure alcohol)
* TEDB SK still wine (1.7.2025): 0 EUR per hl of product
* TEDB SK ethyl alcohol (1.7.2025): 1490.4 EUR per hl of pure alcohol
-/

namespace SkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataStepBp := 100,  -- zákon 222/2004 Z. z. § 50 (1): "koeficientu vypočítaného podľa odseku 2 a zaokrúhleného na dve desatinné miesta nahor" (two decimals of the coefficient up = whole percent up) (OWN1, 2026-11-29)
    name := "Daň z pridanej hodnoty", standard := 2300, reduced := 1900, superReduced := 500, threshold := 50000,
    classOf := fun gd => match gd with
      | .medicines | .hotels => .superReduced
      | .electricity => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "zákon 222/2004 Z. z. § 27 (1) 23 %, (2) 19 %, (3) 5 %; § 4 (1) (50 000 eur)"

/-- Act222/2004ss27/29/31,Annex7points1-3 and7apoints1-2, effective2025.
Official MinistryofFinance full text (read2026-11-26):
https://www.mfsr.sk/files/en/taxes-customs-accounting/indirect-taxes/vat/act-222/2004-coll-on-value-added-tax/in-wording-effective-from-1-january-2025/222_2004from01012025_f.pdf
Medicine means chapter30pharmaceuticals; hotels mean CPA55accommodation; electricity
means CN27160000. Qualifying printedbooks contain<=50%advertising. Qualifying press
is CN49021000, published>=4times/week,<=50%advertising and<=10%eroticcontent.
The sub field supplies those legal qualifications. Untyped food/publication/provider
classes are not made generally eligible by these representative cases. -/
def productSource : String := "Act222/2004ss27/29/31,Annex7/7a (2025), official MinistryofFinance; qualified domestic products/providers; https://www.mfsr.sk/en/taxes-customs-accounting/indirect-taxes/vat/act-222/2004-coll-on-value-added-tax/in-wording-effective-from-1-january-2025/"

def selectedGood (gd : Good) : Bool := gd == .medicines || gd == .hotels || gd == .electricity

def explicitBp (s : Spend) (x : SpendX) : Option Int :=
  if x.imported || s.amount < 0 then none else
  if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.unstated then some (vat.rate (vat.classOf s.good)) else
  match s.good with
  | .books => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«qualifyingPrintedBook» then some 500 else if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«advertisingOver50Percent» then some 2300 else none
  | .newspapers => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«qualifyingFrequentPress» then some 500 else if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«advertisingOver50Percent» || SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«eroticOver10Percent» then some 2300 else none
  | .food => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«freshPotatoes» then some 500 else if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«chocolate» then some 1900 else none
  | .restaurants => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«foodOnly» then some 500 else if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«nonAlcoholicBeverage» then some 1900 else if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«alcoholOverHalfPercent» then some 2300 else none
  | .health => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«regulatedFacility» then some 0 else none
  | .education => if SkGlobal.SkSub.ofText x.sub == SkGlobal.SkSub.«statutoryProvider» then some 0 else none
  -- f33 (2026-11-26): a good whose rate does not turn on a `sub` (every good but the six above) keeps its own rate
  -- when the line carries one: the `sub` of a cigarette line ("ordinary") is an excise fact, not a VAT one. Zákon
  -- 222/2004 Z. z. § 27 (1), as in force from 1.1.2025 (held `sk/law/dph_20250101.txt`): "Základná sadzba dane na
  -- tovary a služby je 23 % zo základu dane."; the reduced rates of § 27 (2), (3) apply only to the listed goods.
  -- Before, such a line returned `none`, `productReady` failed and the whole basket lost its VAT line.
  | _ => some (vat.rate (vat.classOf s.good))

def productRoute (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (s,x) => selectedGood s.good || SkGlobal.SkSub.ofText x.sub != SkGlobal.SkSub.unstated)

/-- Calendar validation for the dated2025 product interface. -/
def productDateValid (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def productReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && (consumptionC g).all (fun (s,x,c) =>
    c.origin == TaxKernel.Global.OriginIn.absent && (x.date == TaxKernel.Global.DateIn.absent || (productDateValid x.date.text))
    && (explicitBp s x).isSome)

def basketCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !productRoute g then [vat.basketCharge g.consumption vatStatute] else
  if !productReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let r := (explicitBp s x).getD 0
    divR .down (s.amount * r) (BP+r))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := productSource)]

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Spotrebná daň z minerálneho oleja (benzín)", perUnitNum := 514, perUnitDen := 1000, statute := "zákon 98/2004 Z. z. § 7 (1) a): 514 eur / 1 000 l" },
      { good := .diesel, name := "Spotrebná daň z minerálneho oleja (plynový olej)", perUnitNum := 368, perUnitDen := 1000, statute := "zákon 98/2004 Z. z. § 7 (1) d): 368 eur / 1 000 l" },
      { good := .heatingOil, name := "Spotrebná daň z minerálneho oleja (plynový olej na vykurovanie)", perUnitNum := 368, perUnitDen := 1000, statute := "zákon 98/2004 Z. z. § 6 (1) d) (znenie od 1. 1. 2025): 368 eur / 1 000 l plynového oleja; no heating rate or exemption for gas oil" },
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 913, perUnitDen := 10000, adValoremBp := 2500, minNum := 37, minDen := 250, statute := "TEDB SK manufactured tobacco (1.7.2025): 91.3 EUR per 1 000 cigarettes + 25.0 % of the retail selling price, at least 148 EUR per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 3587, perUnitDen := 1000, onPureAlcohol := true, statute := "TEDB SK beer (1.7.2025): 3.587 EUR per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB SK still wine (1.7.2025): 0 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 1863, perUnitDen := 125, onPureAlcohol := true, statute := "TEDB SK ethyl alcohol (1.7.2025): 1490.4 EUR per hl of pure alcohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- Act106/2004ss5(7),6(2)-(4): sum91.30EUR/1000+25%retail,minimum148EUR/1000; officialSlov-Lex text read via heldmirror
https://static.slov-lex.sk/static/SK/ZZ/2004/106/
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 913 * 10000 + pos s.amount * 2500 * 10000 * 1000) (10000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 37) (250 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Spotrebna dan z cigariet" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Act106/2004ss5(7),6(2)-(4): sum91.30EUR/1000+25%retail,minimum148EUR/1000; officialSlov-Lex text read via heldmirror; https://static.slov-lex.sk/static/SK/ZZ/2004/106/")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 DPH, 5121 SDMO", covers := [.vat, .excise],
     run := fun args g prev =>
       basketCharges g
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes))
       ++ cigaretteCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SK 5111/5121: Slov-Lex consolidations from 2025-01-01", "SK 5121 gap pass: Spotrebné dane z tabaku, liehu, piva, vína (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if productRoute g then
    (if !productReady g then ["5111 grade C: qualified2025 domestic category/sub and valid date required; imported supplies and unknown qualifications unpriced"] else
     ["Representative reduced products and qualified sub categories implemented from2025Annex7/7a; untyped food/publication/provider eligibility and remaining exemptions require separate facts"])
   else if !g.consumption.isEmpty then ["Legacy unqualified categories retain standard23%; qualification of food, publications and providers requires sub facts; remaining exemptions are not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["tobacco and alcohol duties (zákony 106/2004, 530/2011) not reached (Slov-Lex static file 404)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .heatingOil) then ["heating oil read as gas oil (§ 6 (1) d), 368 eur / 1 000 l); a vykurovací olej of the e) codes (2710 19 62-67 ...) bears 111,50 eur / 1 000 kg instead (per kg: not computed)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 SK: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 123 } == 23
#guard vat.net { turnover := 50000, sales := [{ good := .other, net := 50000 }] } == 0
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 514
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 368
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 368
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1341
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 17
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 596

end SkGlobal.Consumption
