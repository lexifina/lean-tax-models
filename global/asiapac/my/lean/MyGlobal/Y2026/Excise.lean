import MyGlobal.Model
import TaxKernel.Global2

/-! # Malaysia 2026: excise duty on alcohol and cigarettes (5121; my 5)

Specific rates of the JKDM ezHS tariff's EXCISE column as served on 22.11.2026 (an official customs database view of
the Excise Duties Order 2017 as amended, not the gazetted order; no date of effect per row, taken as in force for all of
2026): beer (2203) RM192.50, still wine (2204.21-30) and spirits (2208.20-60) RM165.00 per litre of 100 % vol.,
cigarettes (2402.20.9000) RM0.42 per stick. Not modelled (listed): any ad valorem part (not shown in the column),
sparkling wine (RM495.00), cigars, heated tobacco, e-liquid, and petrol/diesel (the column prints RM0.60 / RM0.40 per
litre, but subsidised-fuel exemption orders were not read). The 2025 rates are not read: key 2025 stays incomplete. -/

namespace MyGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global

def rules : List ExciseRule :=
  [{ good := .beer, name := "Excise duty (beer)", perUnitNum := 19250, perUnitDen := 100, onPureAlcohol := true, statute := "2203.00 RM192.50 per litre of 100 % vol.; JKDM ezHS public tariff (PDK 2025 view, EXCISE column) as served on 2026-11-22 (research entry 5;/my/ezhs_pdk2025_20261122.html); Excise Act 1976, Excise Duties Order 2017 as amended (gazetted order not read; date of effect not shown: taken as in force for all of 2026; press: Budget 2026 rates from 1.11.2025); ad valorem part, if any, not shown" },
   { good := .wine, name := "Excise duty (wine)", perUnitNum := 16500, perUnitDen := 100, onPureAlcohol := true, statute := "2204.21-2204.30 RM165.00 per litre of 100 % vol. (sparkling wine RM495.00 not distinguished); JKDM ezHS public tariff (PDK 2025 view, EXCISE column) as served on 2026-11-22 (research entry 5;/my/ezhs_pdk2025_20261122.html); Excise Act 1976, Excise Duties Order 2017 as amended (gazetted order not read; date of effect not shown: taken as in force for all of 2026; press: Budget 2026 rates from 1.11.2025); ad valorem part, if any, not shown" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 16500, perUnitDen := 100, onPureAlcohol := true, statute := "2208.20-2208.60 RM165.00 per litre of 100 % vol.; JKDM ezHS public tariff (PDK 2025 view, EXCISE column) as served on 2026-11-22 (research entry 5;/my/ezhs_pdk2025_20261122.html); Excise Act 1976, Excise Duties Order 2017 as amended (gazetted order not read; date of effect not shown: taken as in force for all of 2026; press: Budget 2026 rates from 1.11.2025); ad valorem part, if any, not shown" },
   { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 42, perUnitDen := 100, statute := "2402.20.9000 RM0.42 per stick; JKDM ezHS public tariff (PDK 2025 view, EXCISE column) as served on 2026-11-22 (research entry 5;/my/ezhs_pdk2025_20261122.html); Excise Act 1976, Excise Duties Order 2017 as amended (gazetted order not read; date of effect not shown: taken as in force for all of 2026; press: Budget 2026 rates from 1.11.2025); ad valorem part, if any, not shown" }]

/-- Lines without a quantity book no charge (listed). -/
def excise26 : Family :=
  { exciseRuleFamily "Excise duty" rules with run := fun _ g _ => (exciseRuleCharges rules g).filter (0 < ·.base) }

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => [Good.beer, .wine, .spirits, .cigarettes].contains s.good) then
    ["5121 Excise duty: ad valorem part (if any) not shown in the tariff column used; not modelled"] else [])
  ++ (if g.consumption.any (fun s => [Good.beer, .wine, .spirits, .cigarettes].contains s.good && s.quantity <= 0) then
    ["5121 Excise duty: quantity (litres, sticks) not given; not computed"] else [])
  ++ (if g.consumption.any (fun s => [Good.tobaccoOther, .petrol, .diesel].contains s.good) then
    ["5121 Excise duty (other tobacco, petrol, diesel): 2026 not modelled (incomplete)"] else [])

def d (s : Spend) : List Int := (rules.filter (·.appliesTo 2026 s {})).map (·.dutyOn s {})
-- 10 l of beer at 5 %: 0.5 l of alcohol x 192.50 = 96.25 (rounded down)
#guard d { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } == [96]
-- 1 l of spirits at 40 %: 0.4 x 165 = 66; 1 l of wine at 12 %: 0.12 x 165 = 19.8
#guard d { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } == [66]
#guard d { good := .wine, amount := 0, quantity := 1000, abvBp := 1200 } == [19]
-- 200 sticks x 0.42 = 84
#guard d { good := .cigarettes, amount := 0, quantity := 200000 } == [84]
#guard d { good := .petrol, amount := 0, quantity := 1000 } == []

end MyGlobal.Y2026.Excise
