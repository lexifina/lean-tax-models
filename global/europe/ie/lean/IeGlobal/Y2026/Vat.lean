import IeGlobal.Consumption
import TaxKernel.Global2

/-! # Ireland 2026: value-added tax with the 9 % rate for catering from 1 July 2026 (5111)

18 of 2025) s. 71 substitutes VATCA 2010 s. 46 (1) (cb), with effect from
1 July 2026: 9 % (was 13.5 % under (c)) for the goods and services of Schedule 3 paras 3(1), 3(3) and 13(3) (food and drink in the course of catering,
hot takeaway food, hairdressing). The basket's `restaurants` is the catering line; hairdressing and takeaway food are not separate goods. Every other
line keeps its 2025 class (23 %, 13.5 % for hotels and heating oil, 9 % for newspapers, electricity and gas to 2030, zero rate for food, books and medicines). -/

namespace IeGlobal.Y2026.Vat
open TaxKernel TaxKernel.Global

def vatFromJuly : Vat :=
  { name := "Value-added tax (from 1 July 2026)", standard := 2300, reduced := 1350, reduced2 := 900, threshold := 42500,
    classOf := fun gd => if gd == .restaurants then .reduced2 else IeGlobal.Consumption.vat.classOf gd }

def st1 : String := IeGlobal.Consumption.vatStatute ++ "; 1 January to 30 June 2026: rates as in 2025"
def st2 : String := "VATCA 2010 s. 46 (1) (cb) 9 % as substituted by Finance Act 2025 (No. 18 of 2025) s. 71, from 1 July 2026, for Sch. 3 paras 3(1), 3(3), 13(3) (catering); other lines as in 2025"

def vat26 : DatedVat := { periods := [{ vat := IeGlobal.Consumption.vat, statute := st1 }, { start := "2026-07-01", vat := vatFromJuly, statute := st2 }] }

/-- Existing declared ordinary domestic threshold facts also apply in2026.
VATCA2/6: EUR85000 qualifying90%goods, EUR42500 services; both calendar years.
Missing/unsupported facts preserve the existing coarse calculation; current-year
crossings still require supply timing. A proven prior-year liability or effective
waiver keeps ordinary VAT active even with current turnover below the threshold. -/
def businessCharges (g : CanonGlobal) : List Charge :=
  if IeGlobal.Consumption.thresholdClass g == "" || !IeGlobal.Consumption.explicitReady g then
    vat26.businessCharges g
  else
    match vat26.vatOn g.year ((g.str? "date").getD "") with
    | some v => IeGlobal.Consumption.businessChargesWith v g
    | none => vat26.businessCharges g

def basketCharges26 (g : CanonGlobal) : List Charge :=
  let xs := consumptionX g
  if xs.isEmpty then [] else
  let n := daysInYear g.year
  let undated := xs.any fun (_, x) => (lineDay g.year x).isNone
  vat26.periods.zipIdx.filterMap fun (p, i) =>
    let d := vat26.daysOf g.year i
    let dated := xs.any fun (_, x) => match lineDay g.year x with
      | some day => vat26.periodAt g.year day == i
      | none => false
    if !dated && (!undated || d == 0) then none else
    let note := if undated && d != n then vat26.splitNote d n else ""
    some (IeGlobal.Consumption.vatBasketCharge p.vat (vat26.linesIn g.year xs i) (p.statute ++ note))

def families : List Family :=
  [{ (vat26.family "5111 VAT (two periods)") with
      run := fun _ g _ => basketCharges26 g ++ businessCharges g }]

#guard (vat26.vatOn 2026 "2026-06-30").map (fun v => v.name) == some "Value-added tax"
#guard (vat26.vatOn 2026 "2026-07-01").map (fun v => v.name) == some "Value-added tax (from 1 July 2026)"
#guard IeGlobal.Consumption.vat.embedded { good := .restaurants, amount := 1135 } == 135
#guard vatFromJuly.embedded { good := .restaurants, amount := 1090 } == 90
#guard vatFromJuly.embedded { good := .hotels, amount := 1135 } == 135
#guard vatFromJuly.embedded { good := .clothing, amount := 123 } == 23
#guard vatFromJuly.embedded { good := .electricity, amount := 109 } == 9

end IeGlobal.Y2026.Vat
