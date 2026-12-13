import XkGlobal.Model
import XkGlobal.Y2026.Model
import XkTax.Basic
/-! # XK pins (O8b): exact-value tests of literal sites (expected values from the statute and hand arithmetic) -/
namespace XkGlobal.PinsO8b
open Lean TaxKernel TaxKernel.Global
open XkGlobal.Y2026.Req40GoldVat XkGlobal.Y2026.Req54AdminPenalty

def gl (s : String) : CanonGlobal := match Json.parse s with | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default
def hl (s : String) : HouseholdLine := { (default : HouseholdLine) with raw := (Json.parse s).toOption.getD Json.null }
def presT (r : Int) (act : String) : Int := XkTax.presumptiveTax (hl s!"\{\"adults\":[\{\"xkPresumptiveReceipts\":{r},\"xkPresumptiveActivity\":\"{act}\"}]}")
def pen (it : PenaltyItem) : Int × Int := let o := evalItem it 0; (o.unreduced, o.payable)
def coin : GoldTx := { form := .coin, value := 180, goldContentValue := 100, mintYear := 1801, purityThousandths := 900 }
def truck (kg : Nat) : CanonGlobal := gl s!"\{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"f2\",\"adults\":[\{\"age\":40,\"wages\":1000000}]},\"assets\":[\{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"truck\",\"massKg\":{kg},\"firstRegYear\":2015,\"fuel\":\"diesel\"}]}"

-- provenance: statute (Law 05/L-116 pensions; Basic.mayHavePreretirementWages: contributions up to age 65; 66 none)
#guard XkTax.mayHavePreretirementWages 65 && !XkTax.mayHavePreretirementWages 66
-- provenance: statute (Law 04/L-101 art. 6 employee 5 %: 123457 * 5 % = 6172.85 -> halfUp 6173; age 66 -> 0)
#guard (XkTax.person 40 123457 0 0 0).contrib == 6173 && (XkTax.person 66 123457 0 0 0).contrib == 0
-- provenance: statute (Law 05/L-028 rent: 10 % lump deduction: 12345 - halfUp 1234.5 = 12345 - 1235 = 11110)
#guard (XkTax.person 40 0 0 12345 0).rentNet == 11110
-- provenance: statute (Law 05/L-028 neni 43 par. 2.1 «tre për qind (3%)»: 40001 * 3 % = 1200.03 -> 1200; 50000 -> 1500)
#guard presT 40001 "trade" == 1200 && presT 50000 "trade" == 1500
-- provenance: statute (neni 43 par. 2.1 «nëntë për qind (9%)» services: 40001 * 9 % = 3600.09 -> 3600)
#guard presT 40001 "services" == 3600
-- provenance: statute (neni 43 «jo më pak se ... 37.5€ për tre (3) mujor» = 150/yr: 4000*3% = 120 < 150 -> 150; services 1000*9%=90 -> 150)
#guard presT 4000 "trade" == 150 && presT 1000 "services" == 150
-- provenance: statute (neni 43 «deri në 50.000 €»: 50001 is outside the regime -> 0)
#guard presT 50001 "trade" == 0

-- provenance: statute (Law 05/L-037 art. 62(2), AI MF-05/2016 art. 3(1.7): coin purity >= 900, minted after 1800, value <= 180 % of gold content)
#guard isInvestmentGold coin && !isInvestmentGold { coin with value := 181 } && !isInvestmentGold { coin with mintYear := 1800 } && !isInvestmentGold { coin with purityThousandths := 899 }
-- provenance: statute (art. 62(2) bars: purity >= 995 thousandths, weight >= 1 g = 1000 mg)
#guard isInvestmentGold { weightMg := 1000 } && !isInvestmentGold { weightMg := 999 } && !isInvestmentGold { purityThousandths := 994 }
-- provenance: statute (strict reading of the law text: purity scale 900000 / 995000)
#guard !isInvestmentGold { coin with strictLawText := true } && isInvestmentGold { coin with strictLawText := true, purityThousandths := 900000 } && isInvestmentGold { strictLawText := true, purityThousandths := 995000 } && !isInvestmentGold { strictLawText := true, purityThousandths := 994999 }
-- provenance: statute (Law 05/L-037 art. 27 18 %: non-investment coin 181 -> 181 * 18 % = 32.58 -> down 32; investment coin exempt 0)
#guard (evalTx true { coin with value := 181 }).outputVat == 32 && (evalTx true coin).outputVat == 0

-- provenance: statute (Law 08/L-257 art. 98: 500 €)
#guard pen { article := .a98 } == (500, 500)
-- provenance: statute (Law 08/L-257 art. 99 per unfiled declaration, 3 declarations: business individual 50 -> 150, legal entity 150 -> 450, non-business 20 -> 60)
#guard pen { article := .a99, taxpayerCategory := .businessIndividual, unfiledDeclarations := 3 } == (150, 150) && pen { article := .a99, unfiledDeclarations := 3 } == (450, 450) && pen { article := .a99, taxpayerCategory := .nonBusinessIndividual, unfiledDeclarations := 3 } == (60, 60)
-- provenance: statute (Law 08/L-257 art. 100: 25 % of turnover understatement 123457 = 30864.25 -> 30864)
#guard pen { article := .a100, turnoverUnderstatement := 123457 } == (30864, 30864)
-- provenance: statute (art. 100 understatement > 10 % of correct tax: diff 12346, 10 % of 123457 = 12345.7 -> 25 % = 3086.5 -> 3086; diff 12345 <= 10 % -> 15 % = 1851.75 -> 1851)
#guard pen { article := .a100, correctTax := 123457, declaredTax := 111111, hasDeclaredTax := true } == (3086, 3086) && pen { article := .a100, correctTax := 123457, declaredTax := 111112, hasDeclaredTax := true } == (1851, 1851)
-- provenance: statute (art. 103: 25 % of unpaid withholding 40001 = 10000.25 -> 10000; art. 104: 50 % of levy 40001 = 20000.5 -> 20000; art. 105: 150 €)
#guard pen { article := .a103, unpaidWithholdingTax := 40001 } == (10000, 10000) && pen { article := .a104, levyAmount := 40001 } == (20000, 20000) && pen { article := .a105 } == (150, 150)
-- provenance: statute (art. 109: 30 % of undocumented goods 12345 = 3703.5 -> 3703; voluntary disclosure does not reduce it)
#guard pen { article := .a109, undocumentedGoodsValue := 12345 } == (3703, 3703) && pen { article := .a109, undocumentedGoodsValue := 12345, route := .voluntaryPreNotice } == (3703, 3703)
-- provenance: statute (art. 110 reductions on 500: before notice 25 % -> 125, after notice 50 % -> 250, lump sum 30 % -> 150, installment 50 % -> 250)
#guard pen { article := .a98, route := .voluntaryPreNotice } == (500, 125) && pen { article := .a98, route := .voluntaryPostNotice } == (500, 250) && pen { article := .a98, route := .lumpSum } == (500, 150) && pen { article := .a98, route := .installment } == (500, 250)
-- provenance: statute (art. 110 payment within 15 days -> 50 %: day 15 -> 250, day 16 -> 500; one instalment -> no reduction; art. 103 not reduced by instalments)
#guard pen { article := .a98, route := .prompt15d, daysToPayPenalty := 15, hasDaysToPay := true } == (500, 250) && pen { article := .a98, route := .prompt15d, daysToPayPenalty := 16, hasDaysToPay := true } == (500, 500) && pen { article := .a98, route := .installment, installments := 1 } == (500, 500) && pen { article := .a103, unpaidWithholdingTax := 40001, route := .installment } == (10000, 10000)
-- provenance: statute (no article named: unpaid tax 40001 25 % = 10000; with correct tax 1, 15 % of 40001 = 6000.15 -> 6000)
#guard pen { unpaidTax := 40001 } == (10000, 10000) && pen { unpaidTax := 40001, correctTax := 1 } == (6000, 6000)

-- provenance: statute (Law 04/L-117 road and ecological tax 2026, goods vehicles: under 3.5 t 40 + 10 = 50; 3.5 t and above 90 + 30 = 120)
#guard XkGlobal.F2Vehicles6.dues XkGlobal.F2Vehicles6.family26 (truck 3499) == [50] && XkGlobal.F2Vehicles6.dues XkGlobal.F2Vehicles6.family26 (truck 3500) == [120]

def citDue (to : Nat) : List Int := ((XkGlobal.Y2026.model.computeGlobal [] (gl s!"\{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":\{\"profit\":100000,\"turnover\":{to},\"charitableDonations\":20000}}")).charges.filter (·.tax == "Tatimi në të ardhurat e korporatave")).map (·.due)
-- provenance: statute (Law 06/L-105 art. 11(1) «dhjetë për qind (10%) të të ardhurave të tatueshme ... para kontributeve»: profit 100000 + donations 20000 = 120000, cap 12000, disallowed 8000, CIT 10 % of 108000 = 10800; turnover 30001 > 30000 still eligible)
#guard citDue 40000 == [10800] && citDue 30001 == [10800]

end XkGlobal.PinsO8b
