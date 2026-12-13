import UkGlobal.Consumption
import TaxKernel.Global2.Dated
import TaxKernel.WellFormed

/-!
# United Kingdom 2026: 5111 VAT, 5121 tobacco products duty and alcohol duty

Sources: `y2026/research/uk.json` (united-kingdom-law: Finance Act 2026, ukpga/2026/11, as enacted 2026-03-18; tables
read on legislation.gov.uk).
* **VAT**: VATA 1994 s. 2 (20 %), Sch. 1 para. 1 (£90,000) in the text current at 2026-10-01; FA 2026 ss. 80-84 touch
  only zero-rating of disability vehicle leases and taxis: unchanged (same `vat` as 2025).
* **Tobacco products duty**, TPDA 1979 Sch. 1 as substituted by FA 2026 s. 90 (in force 6 pm 26 November 2025):
  cigarettes £353.50 per 1,000 + 16.5 % of the retail price, minimum £471.93; by FA 2026 s. 91 from 1 October 2026:
  £394.09 + 16.5 %, minimum £518.75.
* **Alcohol duty**, F(No.2)A 2023 Sch. 7 as substituted by FA 2026 s. 89 from 1 February 2026 (pence per litre of
  alcohol): below 3.5 % 996; 3.5-8.5 % beer 2258, other 2661; 8.5-22 % 3062; above 22 % 3399. Up to 31 January 2026
  the Sch. 7 rates from 1 February 2025 (the 2025 model's `alcoholPence`).
Dated by the line's event date (`Family.dated`): 1.1.2026, 1.2.2026, 1.10.2026.
-/

namespace UkGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global UkGlobal.Consumption

/-- Cigarettes: £`spec` per 1,000 (in 1/100 pence per stick: `spec` × 100) + 16.5 %, minimum £`mn` per 1,000. -/
def tobacco (spec mn : Int) (st : String) : Excise :=
  { rates := [{ good := .cigarettes, name := "Tobacco products duty (cigarettes)", perUnitNum := spec, perUnitDen := 100000,
                adValoremBp := 1650, minNum := mn, minDen := 100000, statute := st }] }

-- Y2026: FA 2026 s. 90 (from 6 pm 26.11.2025): £353.50 + 16.5 %, minimum £471.93 per 1,000
def tobaccoNov25 : Excise := tobacco 35350 47193 "TPDA 1979 Sch. 1 as substituted by FA 2026 s. 90 (from 26.11.2025): higher of 16.5 % of retail price + £353.50 / 1 000 and £471.93 / 1 000"

-- provenance: property (well-formedness of the parameter record)
theorem tobaccoNov25_valid : TaxKernel.Global.Excise.wf tobaccoNov25 = true := by decide
-- Y2026: FA 2026 s. 91 (from 1.10.2026): £394.09 + 16.5 %, minimum £518.75 per 1,000
def tobaccoOct26 : Excise := tobacco 39409 51875 "TPDA 1979 Sch. 1 as substituted by FA 2026 s. 91 (from 1.10.2026): higher of 16.5 % of retail price + £394.09 / 1 000 and £518.75 / 1 000"

-- provenance: property (well-formedness of the parameter record)
theorem tobaccoOct26_valid : TaxKernel.Global.Excise.wf tobaccoOct26 = true := by decide

/-- Y2026: F(No.2)A 2023 Sch. 7 as substituted by FA 2026 s. 89 (from 1.2.2026), pence per litre of alcohol. -/
def alcoholPence26 (g : Good) (abvBp : Int) : Int :=
  if abvBp < 350 then 996
  else if abvBp < 850 then (if g == .beer then 2258 else 2661)
  else if abvBp ≤ 2200 then 3062 else 3399

def alcoholDuty26 (s : Spend) : Int := divR .down (s.quantity * s.abvBp * alcoholPence26 s.good s.abvBp) (BP * 1000 * 100)

def alcoholCharges26 (xs : List Spend) : List Charge :=
  (xs.filter fun s => s.good == .beer || s.good == .wine || s.good == .spirits).map fun s =>
    charge .excise "Alcohol duty" s.quantity id (fun _ => alcoholDuty26 s) (event := s.good.name) (bearer := .consumer)
      (statute := "F(No.2)A 2023 s. 48, Sch. 7 as substituted by FA 2026 s. 89 (rates from 1.2.2026)")

def vatStatute26 : String := vatStatute ++ "; 2026: unchanged (VATA 1994 s. 2, Sch. 1 para. 1 as current at 2026-10-01)"

/-- Tab vatclass (1 Dec 2026): a basket line's sub-category (`"sub"`) that puts it on the other side of a Sch. 8 line
(VATA 1994 as current in 2026; HMRC VAT Notice 701/14 s. 3.4.2, 3.8.1; Notice 714; VBOOKS8509):
* `food` + `"confectionery"`: Group 1 excepted item 2, confectionery, which includes biscuits wholly or partly covered
  with chocolate (Note 5); a cake is not confectionery (United Biscuits (UK) Ltd, LON/91/160: Jaffa Cakes are cakes);
* `food` + `"potatoCrisps"`: Group 1 excepted item 5, potato crisps, sticks, puffs and similar products made from the
  potato, potato flour or potato starch (Procter & Gamble UK v HMRC [2009] EWCA Civ 407);
* `food` + `"hotTakeaway"`: Group 1 general items exclude catering; Note 3 (b): hot food for consumption off the
  premises is catering (Sub One Ltd v HMRC [2014] EWCA Civ 773);
* `books` + `"audiobook"`: Group 3 item 7 zero-rates e-publications except those wholly or predominantly devoted to
  audio content;
* `clothing` + `"childrens"`: Group 16 item 1, articles designed as clothing for young children and not suitable
  for older persons: zero rate.
Any other sub-category keeps the class of its good. -/
def subClass26 (gd : Good) (sub : String) : Option RateClass :=
  match gd, sub with
  | .food, "confectionery" | .food, "potatoCrisps" | .food, "hotTakeaway" | .books, "audiobook" => some .standard
  | .clothing, "childrens" => some .zero
  | _, _ => none

def subStatute26 (sub : String) : String :=
  match sub with
  | "confectionery" => "Sch. 8 Group 1 excepted item 2 and Note 5 (confectionery, incl. biscuits wholly or partly covered with chocolate): standard rate"
  | "potatoCrisps" => "Sch. 8 Group 1 excepted item 5 (potato crisps and similar potato products): standard rate"
  | "hotTakeaway" => "Sch. 8 Group 1 Note 3 (b) (hot food for consumption off the premises is catering): standard rate"
  | "audiobook" => "Sch. 8 Group 3 item 7 (e-publications, not audio content): standard rate"
  | "childrens" => "Sch. 8 Group 16 item 1 (young children's clothing): zero rate"
  | _ => ""

/-- VAT on the basket: one charge per line whose sub-category `subClass26` names, at that class; the other lines as one
basket charge, which is the 2025 charge unchanged when no line has such a sub-category. -/
def basketCharges26 (g : CanonGlobal) : List Charge :=
  let xs := consumptionX g
  let plain := (xs.filter fun (s, x) => (subClass26 s.good x.sub).isNone).map (·.1)
  let moved := xs.filterMap fun (s, x) => (subClass26 s.good x.sub).map fun c => (s, x.sub, c)
  (if plain.isEmpty then [] else [vat.basketCharge plain vatStatute26])
  ++ moved.map fun (s, sub, c) =>
    ({ vat with classOf := fun _ => c }).basketCharge [s] (vatStatute26 ++ "; line " ++ s.good.name ++ "/" ++ sub ++ ": " ++ subStatute26 sub)

set_option linter.unusedVariables false in
def fam (tob : Excise) (alc : List Spend → List Charge) : Family :=
  { name := "5111 VAT, 5121 tobacco and alcohol duty", covers := [.vat, .excise],
    run := fun args g prev =>
      basketCharges26 g
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
      ++ tob.charges g.consumption
      ++ alc g.consumption }

def families : List Family :=
  [{ Family.dated "5111 VAT, 5121 tobacco and alcohol duty" [.vat, .excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), fam tobaccoNov25 alcoholCharges),
               ((TaxKernel.Global.CalDay.ymd 2026 2 1), fam tobaccoNov25 alcoholCharges26),
               ((TaxKernel.Global.CalDay.ymd 2026 10 1), fam tobaccoOct26 alcoholCharges26)])
     with id := some UkGlobal.FamilyIds.fam5111Vat5121TobaccoAndAlcoholDuty }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((UkGlobal.Consumption.unsupported args g).filter fun s => !s.startsWith "alcohol duty at the rates" && !s.startsWith "fuel duty")
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["alcohol duty by the event date (Sch. 7 rates from 1 February 2025 to 31 January 2026, FA 2026 s. 89 rates from 1 February 2026); draught relief (s. 50), small producer relief and the cider rates not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["vaping products duty (FA 2026, from 1 October 2026) not modelled"] else [])

-- 2026 values and the year boundary
def cig (amt : Int) : Spend := { good := .cigarettes, amount := amt, quantity := 1000000 }
-- 1,000 cigarettes at £700: 353.50 + 115.50 = 469 < minimum 471.93 (2025 rule: 334.58 + 115.50 = 450.08 ≥ 446.67, each part rounded down: 449)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tobaccoNov25.charges [cig 700]).map (·.due) == [471]
#guard (UkGlobal.Consumption.excise.charges [cig 700]).map (·.due) == [449]
-- at £800: 394.09 + 132 = 526.09 (from 1.10.2026)
#guard (tobaccoOct26.charges [cig 800]).map (·.due) == [526]
-- 10 litres of wine at 12 %: 1.2 l of alcohol x £30.62 = 36.74 (2025 rate £29.54: 35.44)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard alcoholDuty26 { good := .wine, amount := 100, quantity := 10000, abvBp := 1200 } == 36
#guard alcoholDuty { good := .wine, amount := 100, quantity := 10000, abvBp := 1200 } == 35
-- 1 litre of spirits at 40 %: 0.4 l x £33.99 = 13.59 (2025: 13.11)
#guard alcoholDuty26 { good := .spirits, amount := 30, quantity := 1000, abvBp := 4000 } == 13
-- beer 10 litres at 5 %: 0.5 l x £22.58 = 11.29 (2025: 10.89)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard alcoholDuty26 { good := .beer, amount := 40, quantity := 10000, abvBp := 500 } == 11
#guard alcoholDuty { good := .beer, amount := 40, quantity := 10000, abvBp := 500 } == 10

-- tab vatclass: the sub-categories and an unchanged basket without them
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard subClass26 .food "confectionery" == some .standard
#guard subClass26 .clothing "childrens" == some .zero
#guard subClass26 .food "" == none
#guard subClass26 .clothing "confectionery" == none
#guard ({ vat with classOf := fun _ => RateClass.standard }).embedded { good := .food, amount := 120 } == 20
#guard ({ vat with classOf := fun _ => RateClass.zero }).embedded { good := .clothing, amount := 120 } == 0

end UkGlobal.Y2026.Consumption

-- B9 statute tests: begin (alcohol and tobacco 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 1 to 10 litres and 1 000 cigarettes, so the pence of each rate round away. F(No.2)A 2023
Sch. 7 as substituted by FA 2026 s. 89 (law/fa2026_s89_20261211.txt, Tables 1-2: less than 3.5 % £9.96; beer at least 3.5 %
but less than 8.5 % £22.58; spirits, wine and other fermented products in that band £26.61; at least 8.5 % but not
exceeding 22 % £30.62; exceeding 22 % £33.99 per litre of alcohol), on 1 000 000 litres: beer 5 % -> 50 000 l x 22.58 =
1 129 000; wine 5 % -> 50 000 x 26.61 = 1 330 500; wine 8.5 % -> 85 000 x 30.62 = 2 602 700; spirits 22 % -> 220 000 x 30.62 =
6 736 400; 22.01 % -> 220 100 x 33.99 = 7 481 199; 40 % -> 400 000 x 33.99 = 13 596 000; beer 3.49 % -> 34 900 x 9.96 =
347 604; beer 3.5 % -> 35 000 x 22.58 = 790 300 (pounds, rounded down).
TPDA 1979 Sch. 1 as substituted by FA 2026 s. 91 from 1.10.2026 (law/fa2026_s91_20261211.txt: "16.5% of the retail price
plus £394.09 per thousand cigarettes", minimum £518.75) on 1 000 000 cigarettes at £987,654: 394 090 + 162 962.91 =
557 052.91 -> 557 052; s. 90 (from 26.11.2025: £353.50, minimum £471.93): at £987,654 -> 353 500 + 162 962.91 -> 516 462;
at £700,000 -> 353 500 + 115 500 = 469 000 < 471 930 -> 471 930. -/
-- provenance: statute (F(No.2)A 2023 Sch. 7 Tables 1-2 as substituted by FA 2026 s. 89, law/fa2026_s89_20261211.txt, via anchor anchor_UkGlobal_Y2026_Consumption_alcoholPence26)
#guard [(TaxKernel.Global.Good.beer, 500, 1129000), (.wine, 500, 1330500), (.wine, 850, 2602700), (.spirits, 2200, 6736400),
    (.spirits, 2201, 7481199), (.spirits, 4000, 13596000), (.beer, 349, 347604), (.beer, 350, 790300)].all fun (g, a, due) =>
  UkGlobal.Y2026.Consumption.alcoholDuty26 { good := g, amount := 1, quantity := 1000000000, abvBp := a } == due
-- provenance: statute (TPDA 1979 Sch. 1 as substituted by FA 2026 ss. 90-91, law/fa2026_s91_20261211.txt, via anchors anchor_UkGlobal_Y2026_Consumption_tobaccoOct26 / anchor_UkGlobal_Y2026_Consumption_tobaccoNov25)
#guard (UkGlobal.Y2026.Consumption.tobaccoOct26.charges [{ good := .cigarettes, amount := 987654, quantity := 1000000000 }]).map (·.due) == [557052]
#guard (UkGlobal.Y2026.Consumption.tobaccoNov25.charges [{ good := .cigarettes, amount := 987654, quantity := 1000000000 }, { good := .cigarettes, amount := 700000, quantity := 1000000000 }]).map (·.due) == [516462, 471930]
-- B9 statute tests: end
