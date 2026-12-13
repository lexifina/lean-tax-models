import KhGlobal.HealthRisk
import KhGlobal.Corporate
import KhGlobal.Consumption
import KhGlobal.PrivateReceipts
import KhGlobal.BankInterest
import KhGlobal.Social
import KhGlobal.Y2026.Customs
import KhGlobal.Resource
import KhGlobal.Minimum
import KhGlobal.Rental

/-! # KhGlobal: exact-value pins for 2026 literal sites (O9B). Expected values from the law and hand arithmetic. -/

namespace KhGlobal.Pins
open TaxKernel TaxKernel.Global Lean

/-- Parse a test input; apply `f` to the parsed global input. Test helper, no law figure. -/
def onGlobal (s : String) (f : CanonGlobal → Bool) : Bool :=
  match Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => f g
    | .error _ => false)
  | .error _ => false

/-- First income of the parsed input through a per-income amount function. Test helper. -/
def firstIncome (s : String) (f : CanonGlobal → Income → Nat → Except String Int) (v : Int) : Bool :=
  onGlobal s fun g => match g.incomes with
    | i :: _ => (match f g i 0 with | .ok x => x == v | .error _ => false)
    | _ => false

/-- Exact Except result check. Test helper. -/
def okEq (r : Except String Int) (v : Int) : Bool :=
  match r with | .ok x => x == v | .error _ => false

def hh : String := "\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]}"


-- provenance: statute (Law on Taxation 2023 art. 26, law/kh_law_taxation_2023_khm_ocr.txt sha256 05169da1..., line 567 «អត្រា១៤(ដប់បួន )ភាគរយ»: 7,654,321 x 14 % = 1,071,604.94 -> 1,071,604)
#guard KhGlobal.Corporate.wht.amount {kind := .dividend, amount := 7654321} == 1071604
#guard KhGlobal.Corporate.wht.amount {kind := .interest, amount := 7654321} == 1071604
#guard KhGlobal.Corporate.wht.amount {kind := .royalty, amount := 7654321} == 1071604
#guard KhGlobal.Corporate.wht.amount {kind := .services, amount := 7654321} == 1071604

-- provenance: statute (Law on Taxation 2023 VAT rate, same file line 1132 «អត្រា១០(ដប់ )ភាគរយ»: VAT in a tax-inclusive 12,345,670 = 12,345,670 x 10/110 = 1,122,333.6 -> 1,122,333)
#guard KhGlobal.Consumption.vat.embedded {good := .clothing, amount := 12345670} == 1122333

-- provenance: statute (Prakas449/2017 annex1, owners/KH/HEALTH_RISK_LAW.md: 400,001-450,000 -> mean 425,000; 550,001-600,000 -> 575,000; 1,150,001-1,200,000 -> 1,175,000; 1,200,001 and over -> 1,200,000)
#guard okEq (KhGlobal.HealthRisk.monthlyBase 575000) 575000
#guard okEq (KhGlobal.HealthRisk.monthlyBase 1234567) 1200000
#guard okEq (KhGlobal.HealthRisk.monthlyBase 1200000) 1175000
#guard okEq (KhGlobal.HealthRisk.monthlyBase 400001) 425000
#guard (KhGlobal.HealthRisk.monthlyBase 400000).toBool == false
-- provenance: statute (Prakas449/2017 art4 «០,៨ ... ភាគរយ» risk, «២,៦ ... ភាគរយ» health; 14,100,000 x 0.8 % = 112,800; x 2.6 % = 366,600)
#guard KhGlobal.HealthRisk.riskRateBp == 80
#guard KhGlobal.HealthRisk.healthRateBp == 260
#guard divR .down (KhGlobal.HealthRisk.riskRateBp * 14100000) BP == 112800
#guard divR .down (KhGlobal.HealthRisk.healthRateBp * 14100000) BP == 366600

-- provenance: statute (SD144/2021 art4 monthly ceiling «១ ២០០ ០០០(មួយលានពីរសែន)រៀល» x 12 months = 14,400,000)
#guard KhGlobal.Social.nssfCapAnnual == 14400000

-- provenance: statute (Sub-Decree255/2025 owners/KH/CUSTOMS255_LAW.md: group3 «ពី ១៥% មក ៧%» 17 lines + group4 «ពី ៣៥% មក ៧%» 2 lines at 7 %; group5 «ពី ៣៥% មក ១៥%» 11 lines at 15 %)
#guard (KhGlobal.Y2026.nationalLines255.filter (·.adValoremBp == 700)).length == 19
#guard (KhGlobal.Y2026.nationalLines255.filter (·.adValoremBp == 1500)).length == 11

-- provenance: statute (Law on Taxation 2023 art. 25 / Prakas 578 art. 44 via GDT FAQ: 15 % on non-bank interest; 7,654,300 x 15 % = 1,148,145)
#guard firstIncome ("{\"id\":\"t\",\"year\":2026," ++ hh ++ ",\"incomes\":[{\"kind\":\"interest\",\"amount\":7654300,\"person\":0,\"payer\":\"residentSelfAssessmentNonBank\",\"interestInstrument\":\"privateLoan\"}]}") KhGlobal.BankInterest.amount 1148145

-- provenance: statute (Prakas 578/2024 art46(1) «ក្រោម ៥០ ០០០» threshold; 15 % flat: 50,000 x 3/20 = 7,500; 49,980 below threshold -> 0)
#guard okEq (KhGlobal.PrivateReceipts.serviceTax ((Json.parse "{\"serviceSupplies\":[{\"grossValue\":50000,\"recognizedAmount\":50000}]}").toOption.getD Json.null) 50000) 7500
#guard okEq (KhGlobal.PrivateReceipts.serviceTax ((Json.parse "{\"serviceSupplies\":[{\"grossValue\":49980,\"recognizedAmount\":49980}]}").toOption.getD Json.null) 49980) 0

-- provenance: statute (Prakas169 art4 «អត្រា ១០ (ដប់) ភាគរយ», art6(7) exempt «ក្រោម ៥០០ ០០០ (ប្រាំសែន) រៀល» monthly; owners/KH/RENTAL_LAW.md. 12 x 600,000 -> 12 x 60,000 = 720,000; 12 x 500,000 (not below) -> 12 x 50,000 = 600,000; 12 x 499,990 -> 0)
#guard firstIncome ("{\"id\":\"t\",\"year\":2026," ++ hh ++ ",\"incomes\":[{\"kind\":\"rent\",\"amount\":7200000,\"person\":0,\"payer\":\"privateHousehold\",\"rentalAsset\":\"immovable\",\"monthlyGross\":[600000,600000,600000,600000,600000,600000,600000,600000,600000,600000,600000,600000]}]}") KhGlobal.Rental.amount 720000
#guard firstIncome ("{\"id\":\"t\",\"year\":2026," ++ hh ++ ",\"incomes\":[{\"kind\":\"rent\",\"amount\":6000000,\"person\":0,\"payer\":\"privateHousehold\",\"rentalAsset\":\"immovable\",\"monthlyGross\":[500000,500000,500000,500000,500000,500000,500000,500000,500000,500000,500000,500000]}]}") KhGlobal.Rental.amount 600000
#guard firstIncome ("{\"id\":\"t\",\"year\":2026," ++ hh ++ ",\"incomes\":[{\"kind\":\"rent\",\"amount\":5999880,\"person\":0,\"payer\":\"privateHousehold\",\"rentalAsset\":\"immovable\",\"monthlyGross\":[499990,499990,499990,499990,499990,499990,499990,499990,499990,499990,499990,499990]}]}") KhGlobal.Rental.amount 0
-- provenance: statute (Prakas578/2024 art44(2) 10 % withholding on rent paid by a self-assessment taxpayer: 7,654,320 x 10 % = 765,432)
#guard firstIncome ("{\"id\":\"t\",\"year\":2026," ++ hh ++ ",\"incomes\":[{\"kind\":\"rent\",\"amount\":7654320,\"withheld\":765432,\"person\":0,\"payer\":\"residentSelfAssessment\",\"rentalAsset\":\"immovable\"}]}") KhGlobal.Rental.amount 765432

-- provenance: statute (Prakas638/2017 art7(1) «អត្រា ១ ភាគរយ នៃផលរបរប្រចាំឆ្នាំ», Prakas578 art51/57; owners/KH/MINIMUM_CIT_LAW.md: 1 % x 1,234,567,800 = 12,345,678 less ordinary 20 % x 1,000,000 = 200,000 -> 12,145,678)
#guard onGlobal ("{\"id\":\"t\",\"year\":2026,\"entity\":\"company\"," ++ hh ++ ",\"company\":{\"turnover\":1234567800,\"profit\":1000000,\"accountingAssessment\":\"improper\"}}") fun g => okEq (KhGlobal.Minimum.additional g) 12145678

-- provenance: official-example (Prakas174/2024 art4 examples, owners/KH/RESOURCE_CIT_LAW.md lines 43-47. Ex 2: profit 130m, ratio 1020/620 = 1.65; tax 30 % = 39,000,000; band 130-160 at 10 %: 130m x 30/160 = 24,375,000 -> 2,437,500; band 160-165 at 20 %: 130m x 5/165 = 3,939,394 -> 787,879; total «៤២ ២២៥ ៣៧៩» 42,225,379)
#guard onGlobal ("{\"id\":\"t\",\"year\":2026,\"entity\":\"company\"," ++ hh ++ ",\"company\":{\"profit\":130000000,\"flags\":[\"petroleumOperations\"],\"resourceCumulativeIncome\":1020000000,\"resourceCumulativeExpenditure\":620000000}}") fun g => okEq ((KhGlobal.Resource.charges g).map (fun cs => cs.foldl (fun a c => a + c.due) 0)) 42225379
-- provenance: official-example (Prakas174/2024 art4 Ex 3: profit 370m, ratio 2070/960 = 2.16; 111,000,000 + 370m x 30/160 x 10 % = 6,937,500 + 370m x 40/200 x 20 % = 14,800,000 + 370m x 16/216 = 27,407,407 x 30 % = 8,222,222; total 140,959,722)
#guard onGlobal ("{\"id\":\"t\",\"year\":2026,\"entity\":\"company\"," ++ hh ++ ",\"company\":{\"profit\":370000000,\"flags\":[\"petroleumOperations\"],\"resourceCumulativeIncome\":2070000000,\"resourceCumulativeExpenditure\":960000000}}") fun g => okEq ((KhGlobal.Resource.charges g).map (fun cs => cs.foldl (fun a c => a + c.due) 0)) 140959722
-- provenance: official-example (Prakas174/2024 art4 Ex 1: profit 40m, ratio 230/170 = 1.35; 12,000,000 + 40m x 5/135 = 1,481,481 x 10 % = 148,148; total «១២ ១៤៨ ១៤៨» 12,148,148)
#guard onGlobal ("{\"id\":\"t\",\"year\":2026,\"entity\":\"company\"," ++ hh ++ ",\"company\":{\"profit\":40000000,\"flags\":[\"petroleumOperations\"],\"resourceCumulativeIncome\":230000000,\"resourceCumulativeExpenditure\":170000000}}") fun g => okEq ((KhGlobal.Resource.charges g).map (fun cs => cs.foldl (fun a c => a + c.due) 0)) 12148148

end KhGlobal.Pins
