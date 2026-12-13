import IeGlobal.Sub
import IeGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed

/-! # Ireland 2026: value-added tax with the 9 % rate for catering from 1 July 2026 (5111; builder X1)

Research `y2026/research/ie.json` entry 1 (reviewer H2, B): Finance Act 2025 (No. 18 of 2025) s. 71 substitutes VATCA 2010 s. 46 (1) (cb), with effect from
1 July 2026: 9 % (was 13.5 % under (c)) for the goods and services of Schedule 3 paras 3(1), 3(3) and 13(3) (food and drink in the course of catering,
hot takeaway food, hairdressing). The basket's `restaurants` is the catering line; hairdressing and takeaway food are not separate goods. Every other
line keeps its 2025 class (23 %, 13.5 % for hotels and heating oil, 9 % for newspapers, electricity and gas to 2030, zero rate for food, books and medicines). -/

namespace IeGlobal.Y2026.Vat
open TaxKernel TaxKernel.Global

-- VATCA 2010 s. 2 (1) & s. 6 (1) (c)-(d) (FA 2024 s. 78; unchanged in 2026, LRC Revised Act updated to 1 August 2026): goods €85,000 / services €42,500
def vatFromJuly : Vat :=
  { name := "Value-added tax (from 1 July 2026)", standard := 2300, reduced := 1350, reduced2 := 900, threshold := 85000,
    classOf := fun gd => if gd == .restaurants then .reduced2 else IeGlobal.Consumption.vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatFromJuly_valid : TaxKernel.Global.Vat.wf vatFromJuly = true := by decide

def st1 : String := IeGlobal.Consumption.vatStatute ++ "; 1 January to 30 June 2026: rates as in 2025"
def st2 : String := "VATCA 2010 s. 46 (1) (cb) 9 % as substituted by Finance Act 2025 (No. 18 of 2025) s. 71, from 1 July 2026, for Sch. 3 paras 3(1), 3(3), 13(3) (catering); other lines as in 2025"

def vat26With (thr : Int) : DatedVat :=
  { periods := [
      { vat := { IeGlobal.Consumption.vat with threshold := thr }, statute := st1 },
      { start := some (TaxKernel.Global.CalDay.ymd 2026 7 1), vat := { vatFromJuly with threshold := thr }, statute := st2 }] }

def vat26 : DatedVat := vat26With 85000

/-- Existing declared ordinary domestic threshold facts also apply in 2026.
VATCA 2010 s. 2 (1) & s. 6 (1) (c)-(d) (FA 2024 s. 78; unchanged 2026): EUR 85,000 qualifying >=90% goods, EUR 42,500 services; both calendar years.
When vatThresholdClass is omitted, threshold follows sales mix (defaultThreshold g).
A proven prior-year liability or effective waiver keeps ordinary VAT active even with current turnover below the threshold. -/
def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  let cls := IeGlobal.Consumption.thresholdClass g
  if cls == "" || (IeGlobal.Consumption.priorTurnover g < 0 && (cls == "eligibleGoods" || cls == "services")) then
    -- VATCA 2010 s. 2(1), s. 6(1)(c)-(d) (FA 2024 s. 78; unchanged 2026): €85,000 goods / €42,500 services.
    (vat26With (IeGlobal.Consumption.effectiveThreshold g)).businessCharges g
  else if !IeGlobal.Consumption.explicitReady g then
    []
  else
    match vat26.vatOn g.year ((g.str? "date").getD "") with
    | some v => IeGlobal.Consumption.businessChargesWith v g
    | none =>
      let exempt := !IeGlobal.Consumption.waived g
        && IeGlobal.Consumption.priorTurnover g <= IeGlobal.Consumption.limit g
        && g.company.turnover <= IeGlobal.Consumption.limit g
      if exempt then
        [charge .vat "Value-added tax" (isum (g.company.sales.map (·.net))) id (fun _ => 0)
          (eventTag := some .supplies) (bearer := .consumer)
          (statute := "VATCA 2010 ss. 2(1), 6(1)(c)-(d), FA 2024 s. 78, SI 69/2025 reg. 5: eligible 90% goods €85,000, services €42,500; previous/current calendar year")]
      else
        (vat26With 0).businessCharges { g with company := { g.company with turnover := max 1 g.company.turnover } }

/-- Tab vatclass (1 Dec 2026): a basket line's sub-category (`"sub"`) that moves it across a rate line (VATCA 2010 as
in force in 2026; Revenue Tax and Duty Manuals "VAT treatment of Clothing", "VAT treatment of supplies of bread" (May
2025) and "VAT on Food and Drink - Wholesale/Retail"):
* `clothing` + `"childrens"`: Sch. 2 para. 10, clothing and footwear for children under 11 (by age or size): zero rate;
* `food` + `"bakery"`: flour- or egg-based bakery products that are not bread as defined in Sch. 2 para. 8 (1) (fats
  and sugars over 12 % of the weight of flour, e.g. brioche, croissants): Sch. 3 para. 3, the reduced rate (13.5 %);
  Bookfinders Ltd v Revenue Commissioners [2020] IESC 60 (under the earlier 2 % limit);
* `food` + `"confectionery"`: wafers and biscuits wholly or partly covered or decorated with chocolate (or a product
  similar in taste and appearance), chocolates, sweets and similar confectionery are outside Sch. 3 para. 3 and the
  zero rate: the standard rate, s. 46 (1) (a) (23 %) (Revenue manual, food and drink, ss. 5, 5.2, 9);
* `food` + `"hotTakeaway"`: food heated, kept hot or still warm and above air temperature when supplied (hot takeaway
  food that would otherwise be zero-rated): the catering rate of the period, 13.5 % to 30 June 2026 (s. 46 (1) (c)) and
  9 % from 1 July 2026 (s. 46 (1) (cb) as substituted by Finance Act 2025 s. 71) (Revenue manual, ss. 4, 8.1, note 2).
Any other sub-category keeps the rate of its good. -/
def subRate (v : Vat) (gd : Good) (sub : String) : Int :=
  match gd, sub with
  | .clothing, "childrens" => 0
  | .food, "bakery" => v.reduced
  | .food, "confectionery" => v.standard
  | .food, "hotTakeaway" => v.rateOf .restaurants
  | _, _ => v.rateOf gd

def subNote (xs : List (Spend × SpendX)) : String :=
  (if xs.any (fun (s, x) => s.good == .clothing && IeGlobal.IeSub.ofText x.sub == IeGlobal.IeSub.«childrens») then "; children's clothing (line sub-category): Sch. 2 para. 10, zero rate" else "")
  ++ (if xs.any (fun (s, x) => s.good == .food && IeGlobal.IeSub.ofText x.sub == IeGlobal.IeSub.«bakery») then "; bakery product outside the definition of bread (line sub-category): Sch. 2 para. 8 (1), Sch. 3 para. 3, reduced rate" else "")
  ++ (if xs.any (fun (s, x) => s.good == .food && IeGlobal.IeSub.ofText x.sub == IeGlobal.IeSub.«confectionery») then "; chocolate-covered biscuits and confectionery (line sub-category): outside Sch. 3 para. 3, s. 46 (1) (a) standard rate" else "")
  ++ (if xs.any (fun (s, x) => s.good == .food && IeGlobal.IeSub.ofText x.sub == IeGlobal.IeSub.«hotTakeaway») then "; hot takeaway food (line sub-category): the catering rate, s. 46 (1) (c) to 30 June 2026, (cb) from 1 July 2026" else "")

/-- VATCA 2010 ss. 37(1), 46(1)-(2): consolidate identical goods before
whole-euro output. Retain fractional VAT and fractional shares of undated
spending across the applicable 2026 periods for each category independently.
Dates and existing rate classes remain inputs; the existing uniform-day
assumption applies to undated spending. -/
def basketCharges (dv : DatedVat) (g : CanonGlobal) : List Charge :=
  let xs := consumptionX g
  if xs.isEmpty then [] else
  let n := daysInYear g.year
  let undated := xs.any fun (_, x) => (DatedVat.lineDay g.year x).isNone
  let goods := ((xs.map fun (s, _) => s.good).eraseDups)
  let initial : List (Good × (Int × Int)) × List Charge :=
    (goods.map (fun good => (good, (0, 1))), [])
  let (_, out) := dv.periods.zipIdx.foldl (fun st (p, i) =>
    let d := dv.daysOf g.year i
    let dated := xs.any fun (_, x) => match DatedVat.lineDay g.year x with
      | some day => dv.periodAt g.year day == i
      | none => false
    if !dated && (!undated || d == 0) then st else
    let totals := st.1.map fun (good, previous) =>
      let exact := (xs.filter fun (s, _) => s.good == good).foldl (fun acc (s, x) =>
        let weight : Int × Int := match DatedVat.lineDay g.year x with
          | some day => (if dv.periodAt g.year day == i then 1 else 0, 1)
          | none => (d, n)
        let r := subRate p.vat s.good x.sub
        IeGlobal.Consumption.addVatFractions acc
          (pos s.amount * r * weight.1, (BP + r) * weight.2)) (0, 1)
      (good, IeGlobal.Consumption.addVatFractions previous exact)
    let due := isum (totals.map fun (_, f) => divR .down f.1 f.2)
      - isum (st.1.map fun (_, f) => divR .down f.1 f.2)
    let note := if undated && d != n then dv.splitNote d n else ""
    let base := isum ((dv.linesIn g.year xs i).map (·.amount))
    let ch := charge .vat p.vat.name base id (fun _ => due)
      (eventTag := some .basket) (bearer := .consumer)
      (statute := p.statute ++ note ++ "; VATCA 2010 s. 37(1): identical goods consolidated before whole-euro output" ++ subNote xs)
    (totals, st.2 ++ [ch])) initial
  out

def families : List Family :=
  [{ (vat26.family "5111 VAT (two periods)") with
      run := fun _ g _ => basketCharges vat26 g ++ businessCharges g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vat26.vatOn 2026 "2026-06-30").map (fun v => v.name) == some "Value-added tax"
#guard (vat26.vatOn 2026 "2026-07-01").map (fun v => v.name) == some "Value-added tax (from 1 July 2026)"
#guard IeGlobal.Consumption.vat.embedded { good := .restaurants, amount := 1135 } == 135
#guard vatFromJuly.embedded { good := .restaurants, amount := 1090 } == 90
#guard vatFromJuly.embedded { good := .hotels, amount := 1135 } == 135
#guard vatFromJuly.embedded { good := .clothing, amount := 123 } == 23
#guard vatFromJuly.embedded { good := .electricity, amount := 109 } == 9

-- tab vatclass: sub-categories
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard subRate vatFromJuly .clothing "childrens" == 0
#guard subRate vatFromJuly .clothing "" == 2300
#guard subRate vatFromJuly .food "bakery" == 1350
#guard subRate IeGlobal.Consumption.vat .food "bakery" == 1350
#guard subRate vatFromJuly .food "" == 0
#guard subNote [] == ""
#guard subRate vatFromJuly .food "confectionery" == 2300
#guard subRate vatFromJuly .food "hotTakeaway" == 900
#guard subRate IeGlobal.Consumption.vat .food "hotTakeaway" == 1350

end IeGlobal.Y2026.Vat
