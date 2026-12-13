import DkGlobal.Pit
import TaxKernel.WellFormed
import DkGlobal.ChargeIds

/-!
# DK 2025: Merværdiafgift (moms) (5111); excises not modelled in this pass

Source: Bekendtgørelse af lov om merværdiafgift (momsloven), LBK nr 209 af 27/02/2024, retsinformation.dk ELI XML (official; status Valid through 2025), `dk/law/momsl_lbk2024_209.xml`; sha256 in `law/SHA256SUMS`.
* § 33: "Afgiften udgør 25 pct. af afgiftsgrundlaget."
* § 48, stk. 1: registration not required "når de samlede afgiftspligtige leverancer ikke overstiger 50.000 kr. årligt"

## FT review (2026-11-21, third pass): passenger transport
Same LBK nr 209 af 27/02/2024 (`dk/law/momsl_lbk2024_209.txt`). **§ 13, stk. 1**: "Følgende varer og ydelser er
fritaget for afgift: ... 15) Personbefordring. Fritagelsen omfatter dog ikke anden erhvervsmæssig passagerkørsel med bus
end rutekørsel." The household's `transport` is read as exempt passenger transport (non-scheduled commercial bus
excepted, listed).


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), DK excise records for the situation on 1 July 2025 (tobacco 4067, alcohol 4065, energy 4066; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `dk/law/tedb_*.json`).
* TEDB DK manufactured tobacco (1.7.2025): 1935.4 DKK per 1 000 cigarettes + 1.0 % of the retail selling price
* TEDB DK beer (1.7.2025): 48.74 DKK per hl and % vol (= per litre of pure alcohol)
* TEDB DK still wine (1.7.2025): 1126 DKK per hl of product
* TEDB DK ethyl alcohol (1.7.2025): 15000 DKK per hl of pure alcohol
-/

namespace DkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Merværdiafgift (moms)", standard := 2500, threshold := 50000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Momsloven (LBK nr 209 af 27/02/2024) § 33 (25 pct.); § 13 (fritagelser); § 48, stk. 1 (50.000 kr.)"

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", chargeId := some DkGlobal.ChargeIds.ExciseDutyOnCigarettes, perUnitNum := 9677, perUnitDen := 5000, adValoremBp := 100, statute := "TEDB DK manufactured tobacco (1.7.2025): 1935.4 DKK per 1 000 cigarettes + 1.0 % of the retail selling price" },
      { good := .beer, name := "Excise duty on beer", chargeId := some DkGlobal.ChargeIds.ExciseDutyOnBeer, perUnitNum := 2437, perUnitDen := 50, onPureAlcohol := true, statute := "TEDB DK beer (1.7.2025): 48.74 DKK per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", chargeId := some DkGlobal.ChargeIds.ExciseDutyOnStillWine, perUnitNum := 563, perUnitDen := 50, statute := "TEDB DK still wine (1.7.2025): 1126 DKK per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", chargeId := some DkGlobal.ChargeIds.ExciseDutyOnEthylAlcohol, perUnitNum := 150, onPureAlcohol := true, statute := "TEDB DK ethyl alcohol (1.7.2025): 15000 DKK per hl of pure alcohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- Tobaksafgiftsloven consolidatednotice170/2024 section1(1)no1:193.54oere per cigarette plus1%retail; fullformula has no additional minimum
https://www.retsinformation.dk/eli/lta/2024/170/pdf
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 9677 * 10000 + pos s.amount * 100 * 5000 * 1000) (5000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 0) (1 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on cigarettes" (chargeId := some DkGlobal.ChargeIds.ExciseDutyOnCigarettes) s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Tobaksafgiftsloven consolidatednotice170/2024 section1(1)no1:193.54oere per cigarette plus1%retail; fullformula has no additional minimum; https://www.retsinformation.dk/eli/lta/2024/170/pdf")

/-- Spiritusafgiftsloven section2(1), as quoted by Skattestyrelsen E.A.3.1.5:
150DKK per litre of100pct ethanol; multiply product volume and strength before reporting wholeDKK.
https://info.skat.dk/data.aspx?oid=1976656 ; published bottle calculations include0.275L at5.5pct.
The2025 rate is separately recorded by EC TEDB at1July2025. -/
def spiritCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .spirits)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on ethyl alcohol" (chargeId := some DkGlobal.ChargeIds.ExciseDutyOnEthylAlcohol) s.quantity id
    (fun q => divR .down (pos q * pos s.abvBp * 150) 10000000)
    (event := "spirits") (bearer := .consumer)
    (statute := "Spiritusafgiftsloven section2(1):150DKK/L pure alcohol; Skattestyrelsen E.A.3.1.5 https://info.skat.dk/data.aspx?oid=1976656 ; EC TEDB1July2025 rate")

/-- Mineralolieafgiftsloven (LBK nr. 604 af 28/05/2025) § 1, stk. 1, nr. 14/6/2 & § 32 a + CO2-afgiftsloven
(LBK nr. 1353/2020 as amended by lov nr. 683 af 11/06/2024 § 1 nr. 1, effective 1.1.2025 per § 10 stk. 3) § 2, stk. 1:
annual nettoprisindeks-indexed energy + CO2 excise per 1 000 litres at ambient temperature (TEDB 4066 2025-07-01 / 2026-07-01,
SKM Mineralolieafgiftsloven 2026 table). -/
def fuelExcise2025 : Excise :=
  { rates := [
      { good := .petrol, name := "Energiafgift og CO2-afgift (blyfri benzin, 9,8 pct. bio)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftBlyfriBenzin98Pct, perUnitNum := 5299, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 14 & § 32 a (3 457 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 1 842 DKK/1 000 l) = 5 299 DKK/1 000 l (2025, TEDB 4066)" },
      { good := .diesel, name := "Energiafgift og CO2-afgift (svovlfri diesel, 6,8 pct. bio)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftSvovlfriDiesel68P, perUnitNum := 4208, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 6 & § 32 a (2 101 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 2 107 DKK/1 000 l) = 4 208 DKK/1 000 l (2025, TEDB 4066)" },
      { good := .heatingOil, name := "Energiafgift og CO2-afgift (fyringsgasolie)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftFyringsgasolie, perUnitNum := 3502, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 2 & § 32 a (1 241 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 2 261 DKK/1 000 l) = 3 502 DKK/1 000 l (2025, TEDB 4066)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem fuelExcise2025_valid : TaxKernel.Global.Excise.wf fuelExcise2025 = true := by decide

def fuelExcise2026 : Excise :=
  { rates := [
      { good := .petrol, name := "Energiafgift og CO2-afgift (blyfri benzin, 9,8 pct. bio)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftBlyfriBenzin98Pct, perUnitNum := 5353, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 14 & § 32 a (SKM 2026: 3 492 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 1 861 DKK/1 000 l) = 5 353 DKK/1 000 l (2026, TEDB 4066)" },
      { good := .diesel, name := "Energiafgift og CO2-afgift (svovlfri diesel, 6,8 pct. bio)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftSvovlfriDiesel68P, perUnitNum := 4250, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 6 & § 32 a (SKM 2026: 2 122 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 2 128 DKK/1 000 l) = 4 250 DKK/1 000 l (2026, TEDB 4066)" },
      { good := .heatingOil, name := "Energiafgift og CO2-afgift (fyringsgasolie)", chargeId := some DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftFyringsgasolie, perUnitNum := 3538, perUnitDen := 1000,
        statute := "Mineralolieafgiftsloven (LBK 604/2025) § 1 stk. 1 nr. 2 & § 32 a (SKM 2026: 1 254 DKK/1 000 l) + CO2-afgiftsloven § 2 stk. 1 (lov 683/2024 § 1 nr. 1, 2 284 DKK/1 000 l) = 3 538 DKK/1 000 l (2026, TEDB 4066)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem fuelExcise2026_valid : TaxKernel.Global.Excise.wf fuelExcise2026 = true := by decide

def fuelCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil)
  if g.year == 2026 then fuelExcise2026.charges lines else fuelExcise2025.charges lines

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Merværdiafgift (moms)", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ cigaretteCharges g ++ spiritCharges g ++ fuelCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["DK 5111: LBK nr 209 af 27/02/2024 (in force 2024-03-04, Valid at fetch)", "DK 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .transport) then ["transport exempt (§ 13, stk. 1, nr. 15); non-scheduled commercial bus travel is taxable at 25 % (not separated)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 DK: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12500 } == 2500
#guard vat.net { turnover := 50000, sales := [{ good := .other, net := 50000 }] } == 0
#guard vat.embedded { good := .transport, amount := 125 } == 0
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1985
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 243
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 1126
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 6000
#guard fuelExcise2025.duty { good := .petrol, amount := 15000, quantity := 1000000 } == 5299
#guard fuelExcise2025.duty { good := .diesel, amount := 14000, quantity := 1000000 } == 4208
#guard fuelExcise2025.duty { good := .heatingOil, amount := 12000, quantity := 1000000 } == 3502
#guard fuelExcise2026.duty { good := .petrol, amount := 15000, quantity := 1000000 } == 5353
#guard fuelExcise2026.duty { good := .diesel, amount := 14000, quantity := 1000000 } == 4250
#guard fuelExcise2026.duty { good := .heatingOil, amount := 12000, quantity := 1000000 } == 3538

end DkGlobal.Consumption
