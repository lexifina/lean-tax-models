import QaGlobal.Consumption

/-! # Qatar 2026: excise (5121)

Law 2/2026 (MoJ record; in force three months after publication, MoJ effectiveDate 2026-07-07; research qa.json
entry 6, A) replaces art. 2 and the 2018 table of Law 25/2018 with Schedule 1 (tobacco and its derivatives, energy
drinks, special-nature goods: 100 %) and Schedule 2 (sweetened drinks per litre by sugar per 100 ml: under 5 g and
artificial sweeteners only 0; 5 to 7.99 g QAR 0.77; 8 g or more QAR 1.06); carbonated drinks are no longer a
category. Before 2026-07-07 the 2018 table applies (as the 2025 model: carbonated drinks 50 %). Dated lines take the
rules of their date; undated lines are split by days. A `softDrinks` or `sweetenedDrinks` line takes the Schedule 2
tiers from 2026-07-07 (without `"sugarMg100ml"`: no tier, 0). Builder 3. -/

namespace QaGlobal.Y2026
open TaxKernel TaxKernel.Global

def before (e : ExciseRule) : ExciseRule := { e with validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 7) }
def after (e : ExciseRule) (st : String) : ExciseRule := { e with validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 7), validTo := none, statute := st }

def sweet (sub : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "الضريبة الانتقائية", sugarBands := [(5000, 77, 100), (8000, 106, 100)],
    validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 7),
    statute := "Law 25/2018 as amended by Law 2/2026, Schedule 2 (from 2026-07-07): sweetened drinks per litre, QAR 0 / 0.77 / 1.06 by sugar per 100 ml" }

def sched1 : String := "Law 25/2018 art. 2 as replaced by Law 2/2026, Schedule 1 (from 2026-07-07): 100 %"

def excise26 : List ExciseRule :=
  (QaGlobal.excise.map before)
  ++ [after (QaGlobal.excise.getD 0 default) sched1, after (QaGlobal.excise.getD 1 default) sched1,
      after (QaGlobal.excise.getD 3 default) sched1, sweet "softDrinks", sweet "sweetenedDrinks"]

def consumption26 : Family :=
  { QaGlobal.consumption with run := fun _ g _ => QaGlobal.consumptionChargesWith excise26 g }

def consumptionFamilies26 : List Family := [consumption26]

/- Guards (dated lines): carbonated drinks 150 QAR in March pay 50 (50 % before tax), in August the litre tiers: 10
litres at 8 g pay 10 (10.6 down); energy drinks 100 % in both halves; tobacco 3 000 -> 1 500 in both halves. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((excise26.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 150 } { sub := "softDrinks", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)) }) == 50
#guard ((excise26.getD 7 default).dutyOn { good := .nonAlcoholic, amount := 150, quantity := 10000 } { sub := "softDrinks", sugarMg100ml := 8000, date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 1)) }) == 10
#guard ((excise26.getD 6 default).dutyOn { good := .nonAlcoholic, amount := 200 } { sub := "energyDrinks", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 1)) }) == 100
#guard ((excise26.getD 4 default).dutyOn { good := .cigarettes, amount := 3000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 1)) }) == 1500
#guard excise26.length == 9

end QaGlobal.Y2026
