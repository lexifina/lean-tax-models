import BnGlobal.Pit
import TaxKernel.Global2

/-!
# Brunei 2025: consumption taxes (P1, first pass)

First pass (R3, 2026-11-21): VAT/GST (not levied) (grade B); Excise duties (grade C). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace BnGlobal.Consumption
open TaxKernel TaxKernel.Global

/-! ## Excise duties (5121; 2025 fix, builder 6, research K bn 1, grade B)
Customs Import Duties and Excise Duties Order as amended, read through the Royal Customs and Excise Department's Brunei
Darussalam Tariff and Trade Classification 2012 (BTTC 2012, Excise column; customs.gov.bn upload of 3.2026) and the MOFE
release on the amendments in force from 17 May 2023: cigarettes (2402.20) $0.25 per stick; beer made from malt (2203.00)
$30 per decalitre ($3 per litre). The Order's own text (agc.gov.bn) was not read and BTTC 2012 predates the AHTN 2022
restructuring: grade B. Cigars and cigarillos ($200/kg), beedies ($120/kg), sweetened drinks of high sugar content
($4/dal; the threshold is not in the release), e-cigarette liquid ($3/ml), spirits and wine (rows not read), motor
fuel (column unclear) and motor cars (15 % CKD, 10-45 % CBU): listed, not computed. -/
def exciseRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 25, perUnitDen := 100,
     statute := "Customs Import Duties and Excise Duties Order, excise column (BTTC 2012) 2402.20: $0.25 per stick" },
   { good := .beer, name := "Excise duty (beer)", perUnitNum := 3,
     statute := "Customs Import Duties and Excise Duties Order, excise column (BTTC 2012) 2203.00: $30 per decalitre" }]

def families : List Family :=
  [{ exciseRuleFamily "Excise duties" exciseRules with run := fun _ g _ => (exciseRuleCharges exciseRules g).filter (0 < ·.base) }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no GST or VAT Act in the Laws of Brunei (AGC laws index, world/B15-no-pit/bn/law/agc_brulaw.html)" }]

def notes : List String := ["BN 5121: excise duty on cigarettes ($0.25 per stick) and beer ($30 per decalitre), BTTC 2012 excise column (Order text not read: B); other excisable goods listed"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Excise duties: other tobacco not computed (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine || s.good == .spirits) then ["5121 Excise duties: wine and spirits not computed (rows not read; grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Excise duties: non-alcoholic drinks not computed; applicable conditions not read (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Excise duties: motor fuel not computed (BTTC column unclear; grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 200 cigarettes x $0.25 = 50; 10 litres of beer x $3 = 30 ($30 per decalitre); wine nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [50]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [0]
#guard dx 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [30]
#guard dx 2025 { good := .wine, amount := 0, quantity := 10000, abvBp := 1200 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == []

end BnGlobal.Consumption
