import NoGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead
import NoGlobal.Sub

/-! # Norway 2026: særavgifter on alcohol, cigarettes and road use (builder 5, research I c2025/no.json entry 2, I2)

Lovdata texts of the Stortingsvedtak for 2026 (`research/src/no`): FOR-2025-12-18-2753 § 1 (alkohol: brennevinsbasert
9,23 per volumprosent per liter; annen 3,72 / 13,98 / 24,20 per liter in the bands over 0,7 / 2,7 / 3,7 t.o.m. 2,7 /
3,7 / 4,7 vol %, over 4,7 t.o.m. 22 5,41 per volumprosent per liter), FOR-2025-12-18-2754 § 1 (sigaretter 3,31 per
stk.), FOR-2025-12-18-2759 § 1 (veibruksavgift bensin 3,77, autodiesel 2,28 per liter) as amended by vedtak 26.3.2026
nr. 486: kr 0 for every fuel from 1 April to 1 September 2026 (Lovdata: in force 1.4.2026, reversed from 1.9.2026).
Dated rules (validTo exclusive); an undated purchase is spread over the year by the kernel. -/

namespace NoGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global NoGlobal.Consumption

def alkStatute26 : String := "Stortingsvedtak om avgift på alkohol for 2026 (FOR-2025-12-18-2753) § 1"
def saerRules26 : List ExciseRule :=
  [{ good := .spirits, name := "Avgift på alkoholholdig drikk", perUnitNum := 923, onPureAlcohol := true, minAbvBp := 70, statute := alkStatute26 ++ ": brennevinsbasert over 0,7 vol %: 9,23 per volumprosent per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 372, perUnitDen := 100, minAbvBp := 70, maxAbvBp := 270, statute := alkStatute26 ++ ": annen over 0,7 t.o.m. 2,7 vol %: 3,72 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 1398, perUnitDen := 100, minAbvBp := 270, maxAbvBp := 370, statute := alkStatute26 ++ ": annen over 2,7 t.o.m. 3,7 vol %: 13,98 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 2420, perUnitDen := 100, minAbvBp := 370, maxAbvBp := 470, statute := alkStatute26 ++ ": annen over 3,7 t.o.m. 4,7 vol %: 24,20 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 541, onPureAlcohol := true, minAbvBp := 470, maxAbvBp := 2200, statute := alkStatute26 ++ ": annen over 4,7 t.o.m. 22 vol %: 5,41 per volumprosent per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 372, perUnitDen := 100, minAbvBp := 70, maxAbvBp := 270, statute := alkStatute26 ++ ": annen over 0,7 t.o.m. 2,7 vol %: 3,72 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 1398, perUnitDen := 100, minAbvBp := 270, maxAbvBp := 370, statute := alkStatute26 ++ ": annen over 2,7 t.o.m. 3,7 vol %: 13,98 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 2420, perUnitDen := 100, minAbvBp := 370, maxAbvBp := 470, statute := alkStatute26 ++ ": annen over 3,7 t.o.m. 4,7 vol %: 24,20 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 541, onPureAlcohol := true, minAbvBp := 470, maxAbvBp := 2200, statute := alkStatute26 ++ ": annen over 4,7 t.o.m. 22 vol %: 5,41 per volumprosent per liter" },
   { good := .cigarettes, name := "Avgift på tobakksvarer (sigaretter)", perUnitNum := 331, perUnitDen := 100, statute := "Stortingsvedtak om avgift på tobakksvarer mv. for 2026 (FOR-2025-12-18-2754) § 1: sigaretter 3,31 per stk." },
   { good := .petrol, name := "Veibruksavgift på drivstoff (bensin)", perUnitNum := 377, perUnitDen := 100, validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 a: bensin per liter kr 3,77 (to 31.3.2026)" },
   { good := .petrol, name := "Veibruksavgift på drivstoff (bensin)", validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 første ledd as worded by vedtak 26.3.2026 nr. 486 (1.4-31.8.2026): bensin per liter kr 0" },
   { good := .petrol, name := "Veibruksavgift på drivstoff (bensin)", perUnitNum := 377, perUnitDen := 100, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 a: bensin per liter kr 3,77 (from 1.9.2026, vedtak 26.3.2026 nr. 486 reversed)" },
   { good := .diesel, name := "Veibruksavgift på drivstoff (autodiesel)", perUnitNum := 228, perUnitDen := 100, validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 b: autodiesel per liter kr 2,28 (to 31.3.2026)" },
   { good := .diesel, name := "Veibruksavgift på drivstoff (autodiesel)", validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 første ledd as worded by vedtak 26.3.2026 nr. 486 (1.4-31.8.2026): autodiesel per liter kr 0" },
   { good := .diesel, name := "Veibruksavgift på drivstoff (autodiesel)", perUnitNum := 228, perUnitDen := 100, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 1), statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2026 (FOR-2025-12-18-2759) § 1 b: autodiesel per liter kr 2,28 (from 1.9.2026, vedtak 26.3.2026 nr. 486 reversed)" }]

/-- CO2-avgift 2026 in øre per standardliter: FOR-2025-12-18-2763 § 1 første ledd bokstav b «Bensin: kr 3,80 per liter»,
bokstav a «Mineralolje (generell sats): kr 4,42 per liter», and the strekpunkt added by FOR-2026-03-26-483 (1.4/1.5–1.9.2026)
«autodiesel: kr 3,09 per liter». -/
def co2Petrol26 : Int := 380
def co2MineralOil26 : Int := 442
def co2AutodieselReduced26 : Int := 309

private def roadFuelCarbon26 (spend : Spend) (raw : Lean.Json) : Option Charge := do
  let exciseDate ← verifiedRoadFuelExciseDate 2026 spend raw
  let day := dateKey exciseDate
  let (name, rate, statute) ← match spend.good with
    | .petrol => some ("CO2-avgift (bensin)", co2Petrol26,
        "FOR-2025-12-18-2763 § 1 første ledd bokstav b: bensin 3,80 kr per standardliter (FOR-2001-12-11-1451 § 3-6-2 første ledd)")
    | .diesel =>
        if 20260501 <= day && day < 20260901 then
          some ("CO2-avgift (mineralolje)", co2AutodieselReduced26,
            "FOR-2025-12-18-2763 § 1 første ledd bokstav a sjette strekpunkt etter FOR-2026-03-26-483 og FOR-2026-03-30-525: autodiesel 3,09 kr per standardliter 1.5–31.8.2026")
        else
          some ("CO2-avgift (mineralolje)", co2MineralOil26,
            "FOR-2025-12-18-2763 § 1 første ledd bokstav a: mineralolje (generell sats) 4,42 kr per standardliter (FOR-2001-12-11-1451 § 3-6-2 første ledd)")
    | _ => none
  let rule : ExciseRule :=
    { good := spend.good, name := name, perUnitNum := rate, perUnitDen := 100, statute := statute }
  return rule.toCharge 2026 spend { date := TaxKernel.Global.DateIn.ofString exciseDate, sub := NoGlobal.NoSub.«fossilRoadFuel».text }

private def roadFuelCarbonCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
    (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).filterMap fun (spend, raw) =>
      roadFuelCarbon26 spend raw

def saerF26 : Family :=
  { name := "5121 Særavgifter (alkohol, tobakk, veibruksavgift)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges saerRules26 g ++ roadFuelCarbonCharges26 g ++ tobaccoMassCharges g ++
      mineralOilSulfurCharges g ++ documentedNoxCharges g }

def dueOn (rs : List ExciseRule) (y : Nat) (s : Spend) (d : String) : List Int :=
  (rs.filter (·.appliesTo y s { date := TaxKernel.Global.DateIn.ofString d })).map (·.dutyOn s { date := TaxKernel.Global.DateIn.ofString d })

-- changed values: 1 l spirits at 40 %: 369 (2025: 361); 10 l beer at 4,5 %: 242 (236); 10 l at 2,5 %: 37 (36);
-- 1 l wine at 12 %: 64 (63); 200 cigarettes 662 (648); 100 l petrol 377 / 0 / 377 around 1.4 and 1.9.2026 (2025: 416)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn saerRules26 2026 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } "2026-06-01" == [369]
#guard dueOn saerRules25 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } "2025-06-01" == [361]
#guard dueOn saerRules26 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 450 } "2026-06-01" == [242]
#guard dueOn saerRules26 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 250 } "2026-06-01" == [37]
#guard dueOn saerRules26 2026 { good := .beer, amount := 0, quantity := 100000, abvBp := 200 } "2026-06-01" == [372]
#guard dueOn saerRules26 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 470 } "2026-06-01" == [242]
#guard dueOn saerRules26 2026 { good := .wine, amount := 0, quantity := 1000, abvBp := 1200 } "2026-06-01" == [64]
#guard dueOn saerRules26 2026 { good := .cigarettes, amount := 0, quantity := 200000 } "2026-06-01" == [662]
#guard dueOn saerRules26 2026 { good := .petrol, amount := 0, quantity := 100000 } "2026-03-31" == [377]
#guard dueOn saerRules26 2026 { good := .petrol, amount := 0, quantity := 100000 } "2026-04-01" == [0]
#guard dueOn saerRules26 2026 { good := .petrol, amount := 0, quantity := 100000 } "2026-08-31" == [0]
#guard dueOn saerRules26 2026 { good := .petrol, amount := 0, quantity := 100000 } "2026-09-01" == [377]
#guard dueOn saerRules26 2026 { good := .diesel, amount := 0, quantity := 100000 } "2026-03-31" == [228]
#guard dueOn saerRules26 2026 { good := .diesel, amount := 0, quantity := 100000 } "2026-05-15" == [0]
#guard dueOn saerRules26 2026 { good := .diesel, amount := 0, quantity := 100000 } "2026-12-31" == [228]
#guard dueOn saerRules25 2025 { good := .petrol, amount := 0, quantity := 100000 } "2025-05-15" == [416]

end NoGlobal.Y2026.Consumption
