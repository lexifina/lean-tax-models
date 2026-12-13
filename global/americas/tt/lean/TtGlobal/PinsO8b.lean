import TtGlobal.Model
import TtGlobal.Y2026.Model
import TtGlobal.HouseholdConcepts

/-! # TT pins (O8b): exact-value tests of literal sites (expected values from the statute and hand arithmetic) -/

namespace TtGlobal.PinsO8b
open Lean TaxKernel TaxKernel.Global TtGlobal

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def co (sec : String) (y : Nat) : CanonGlobal := gl s!"\{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"company\":\{\"turnover\":5000000,\"profit\":1234567,\"sector\":\"{sec}\"}}"

def cit26 (sec : String) : List Int := ((TtGlobal.Y2026.model.computeGlobal [] (co sec 2026)).charges.filter (·.tax == "Corporation tax")).map (·.due)
def cit25 (sec : String) : List Int := ((TtGlobal.model.computeGlobal [] (co sec 2025)).charges.filter (·.tax == "Corporation tax")).map (·.due)

-- provenance: statute (Corporation Tax Act Chap. 75:02, First Schedule para 3 (1), tt/law/cta_75.02.txt l.2890 sha256 09a5ef89cbcf093f: «thirty-five per cent per annum»: 35 % x 1,234,567 = 432,098.45 -> 432,098; general rate 30 %: 370,370.1 -> 370,370; 2026)
#guard cit26 "petrochemicalManufacturing" == [432098] ∧ cit26 "naturalGasLiquefaction" == [432098] ∧ cit26 "general" == [370370]
-- provenance: statute (same CTA First Schedule para 3 (1), 2025 key: 35 % x 1,234,567 = 432,098.45 -> 432,098)
#guard cit25 "petrochemicalManufacturing" == [432098] ∧ cit25 "naturalGasLiquefaction" == [432098]

-- provenance: statute (Stamp Duty Act Chap. 76:01 First Schedule as amended by Finance Acts 2018/2020 item (1A), tt/law/sda_76.01_20261211.txt l.2937 sha256 4f982cf89301257f; not amended by Act 14/2025 or Act 16/2026: 1,750,013 -> 12,000 + 25,000 + 0.975 = 37,000; 1,750,014 -> 37,001.05 -> 37,001; 1,250,040 -> 12,000 + 2.0 = 12,002; first-time-buyer 2,250,013 -> 12,500; 2,250,014 -> 12,501)
#guard [TtGlobal.Y2026.ttStampDwelling 1750013 false, TtGlobal.Y2026.ttStampDwelling 1750014 false, TtGlobal.Y2026.ttStampDwelling 1250040 false, TtGlobal.Y2026.ttStampDwelling 2250013 true, TtGlobal.Y2026.ttStampDwelling 2250014 true] == [37000, 37001, 12002, 12500, 12501]

-- provenance: statute (Income Tax Act Chap. 75:01 s. 40 rates 25 % to 1,000,000 then 30 %, 2026: 250,000 + 30 % x 234,567 = 320,370.10 -> 32,037,010 c; para 2 (b) 49.5 % x 1 $ = 49 c on income 5,001)
#guard TtTax26.taxCentsPlain 1234567 == 32037010 ∧ TtTax26.taxCents 5001 == 49

-- provenance: statute (NIB 2026 contribution table tt/law/nib_contributions_20260105.txt sha256 caa44f87b1c2c839, top class 169.50/week employee share x 52 = 881,400 c; Health Surcharge Act 75:05 s. 3 «$8.25 per week» x 52 = 42,900 c; chargeable 1,234,567 - 90,000 - 7 x 881,400/1,000 (6,169) = 1,138,398; tax 250,000 + 30 % x 138,398 = 291,519.40 -> 29,151,940 c)
#guard (let p := TtTax26.person { age := 40, wages := 1234567 }; (p.nis, p.hs, p.chargeable, p.tax)) == (881400, 42900, 1138398, 29151940)

-- provenance: statute (NIB 2026 table: weekly 339.98 below the 340.00 class boundary -> class employee 14.60 x 52 = 75,920 c; National Insurance Act 32:01 s. 36 (2) age 16 to under 65; Health Surcharge Act s. 3 «$8.25» x 52 = 42,900 for age under 60)
#guard [(TtTax26.person { age := 40, wages := 17679 }).nis, (TtTax26.person { age := 16, wages := 10400 }).nis, (TtTax26.person { age := 65, wages := 10400 }).nis, (TtTax26.person { age := 16, wages := 10400 }).hs, (TtTax26.person { age := 59, wages := 10400 }).hs, (TtTax26.person { age := 60, wages := 10400 }).hs] == [75920, 75920, 0, 42900, 42900, 0]

-- provenance: statute (Health Surcharge Act 75:05 s. 3 as amended by Act 10/2021, exchange/law/TT/tt_hs_amend_20261128.pdf sha256 9b55732d493a853e: «more than $469.99 ... $8.25 per week. All other employed persons—$4.80»: 5,640 x 100 = 564,000 c > 563,988 -> 825 x 52 = 42,900; 5,639 -> 480 x 52 = 24,960)
#guard [(TtTax26.person { age := 40, selfEmployment := 5640 }).hs, (TtTax26.person { age := 40, selfEmployment := 5639 }).hs] == [42900, 24960]

-- provenance: statute (National Insurance Act 32:01 s. 36 (2) «not yet attained the age of sixteen years or ... sixty-five years», tt/law/tt_nia_32-01_s-36_gl_20261212.md; NIB 2026 table: Class Z 2.20 x 52 = 11,440 c -> 114; employer share 2 x 75,920 / 100 = 1,518)
#guard [TtGlobal.Y2026.Social.employerNis { age := 15, wages := 10400 }, TtGlobal.Y2026.Social.employerNis { age := 16, wages := 10400 }, TtGlobal.Y2026.Social.employerNis { age := 64, wages := 10400 }, TtGlobal.Y2026.Social.employerNis { age := 65, wages := 10400 }] == [114, 1518, 1518, 114]
-- provenance: statute (2025 NIB table: Class Z 1.79 x 52 = 9,308 c -> 93; top class employer 20.72 x 52 = 107,744 c -> 1,077)
#guard [TtGlobal.Social.employerNis { age := 15, wages := 10400 }, TtGlobal.Social.employerNis { age := 65, wages := 200000 }] == [93, 1077]

-- provenance: statute (Income Tax Act Chap. 75:01 s. 67 (2) and (7), tt/law/75.01.txt sha256 7e40263eae5dbbbf: «“minor” means a person under the age of twenty-one years»; child investment income 12,347: at 20 rule 1 (disponer) 12,347 and rule 3 (own) 0; at 21 rule 1 0 and rule 3 12,347; rules26 = rules25)
#guard (match TtGlobal.HouseholdConcepts.rules26, Lean.Json.parse "{\"age\":20,\"childInvestmentIncome\":12347}", Lean.Json.parse "{\"age\":21,\"childInvestmentIncome\":12347}" with
  | [r1, _, r3], .ok a, .ok b => r1.taxable a a == 12347 && r3.taxable a a == 0 && r1.taxable b b == 0 && r3.taxable b b == 12347
  | _, _, _ => false)

end TtGlobal.PinsO8b
