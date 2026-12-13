import TzGlobal.Model
import TzGlobal.Owner
/-!
# TzGlobal: exact-value pins of 2026-path literals (O5C, 13 Dec 2026)

Each guard fixes one literal at an input where a change of that literal changes the result.
Expected values are worked out by hand from the held texts named in each provenance line
(Finance Act 2025 No. 11 SHA-256 a294f4b5...; Finance Act 2026 No. 2 SHA-256 ea7ad018...;
VAT Act Cap. 148 s. 5(1); Income Tax Act Cap. 332 R.E. 2023 SHA-256 a128d329...).
-/
namespace TzGlobal.PinsO5C
open TaxKernel TaxKernel.Global

def pg (s : String) : Option CanonGlobal :=
  match (Lean.Json.parse s).bind parseGlobal with
  | .ok g => some g
  | .error _ => none

def hh (y : String) (body : String) : Option CanonGlobal :=
  pg ("{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":" ++ y ++ ",\"date\":\"" ++ y ++ "-03-15\",\"id\":\"p\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":0}],\"children\":[]}," ++ body ++ "}")

-- provenance: statute (Cap. 124 Third Schedule, FA2025 ss. 80, 82: "0 cc to 1000 cc 50,000", "1001 cc to 1500 cc 100,000", "1501 cc to 2500 cc 150,000", "2501 cc and above 200,000"; FA2026 s. 57 leaves it unchanged): band edges 1000/1001, 1500/1501, 2500/2501
#guard (TzGlobal.Owner.vehicleLevy "2026").parts.map (fun (_, t) => [1000,1001,1500,1501,2500,2501].map t.amount) == [[50000, 100000, 100000, 150000, 150000, 200000]]
-- provenance: statute (Cap. 124 Third Schedule item 2: "Machinery (Excavators, Bulldozers, Fork Lifts) Heading 84.29 and 84.27" TZS 250,000)
#guard (TzGlobal.Owner.machineryLevy "2026").fixed == 250000
-- provenance: statute (FA2025 s. 34(h): "Made from 100 % Locally Grown Barley" old 620, new 630 TZS per litre)
#guard (TzGlobal.Owner.localBarleyRules "2025").map (·.perUnitNum) == [620, 630]
-- provenance: statute (FA2025 s. 34(a): "Margarine, excluding liquid margarine — Imported" TZS 500 per kg from 1 July 2025)
#guard (TzGlobal.Owner.margarineExciseRules "2025").map (·.perKgNum) == [500]
-- provenance: statute (FA2026 s. 10: margarine old column 500, new 540 TZS per kg from 1 July 2026)
#guard (TzGlobal.Owner.margarineExciseRules "2026").map (·.perKgNum) == [500, 540]

-- provenance: statute (VAT Act Cap. 148 s. 5(1) "eighteen percent", VAT-inclusive cash price): 1,234,567 x 18/118 = 188,323.6 -> 188,323
#guard (hh "2026" "\"consumption\":[{\"good\":\"other\",\"sub\":\"tzOrdinaryDomestic\",\"amount\":1234567,\"vatPaidCash\":true,\"vatMainlandDomestic\":true,\"imported\":false}]").map (fun g => (TzGlobal.Owner.ordinaryCashVat26.run [] g []).map (·.due)) == some [188323]
-- provenance: statute (VAT Act Cap. 148 s. 5(1) "eighteen percent"; non-life property insurance is taxable): 1,234,567 x 18/118 = 188,323
#guard (hh "2026" "\"consumption\":[{\"good\":\"insurance\",\"sub\":\"tzNonlifePropertyInsurance\",\"vatInsuranceKind\":\"ordinaryProperty\",\"amount\":1234567,\"vatPaidCash\":true,\"vatMainlandDomestic\":true,\"imported\":false}]").map (fun g => (TzGlobal.Owner.propertyInsuranceVat.run [] g []).map (·.due)) == some [188323]
-- provenance: statute (FA2025 s. 135 item 13(7) reinsurance taxable before 1 July 2025 at 18 %): 1,234,567 x 18/118 = 188,323
#guard (hh "2025" "\"consumption\":[{\"good\":\"insurance\",\"sub\":\"tzNonlifePropertyInsurance\",\"vatInsuranceKind\":\"reinsurance\",\"amount\":1234567,\"vatPaidCash\":true,\"vatMainlandDomestic\":true,\"imported\":false}]").map (fun g => (TzGlobal.Owner.propertyInsuranceVat.run [] g []).map (·.due)) == some [188323]
-- provenance: statute (VAT Act Cap. 148 s. 5(1) 18 % on the net value of a taxable supply): 1,234,567 x 0.18 = 222,222.06 -> 222,222
#guard (pg "{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"date\":\"2026-03-15\",\"id\":\"p\",\"company\":{\"vatDomesticResident\":true,\"vatLiabilityEstablished\":true,\"vatMainlandDomestic\":true,\"vatBuyerRegistered\":true,\"vatNoWithholding\":true,\"vatRegime\":\"tzRegistered2026\",\"sales\":[{\"good\":\"insurance\",\"sub\":\"tzNonlifePropertyInsurance\",\"net\":1234567,\"exported\":false,\"imported\":false}]}}").map (fun g => (TzGlobal.Owner.propertyInsuranceVat.run [] g []).map (·.due)) == some [222222]
-- provenance: statute (VAT Act Cap. 148 s. 5(1) 18 %): 1,234,567 x 0.18 = 222,222
#guard (pg "{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"date\":\"2025-03-15\",\"id\":\"p\",\"company\":{\"vatRegime\":\"tzRegistered2025\",\"sales\":[{\"good\":\"other\",\"sub\":\"tzOrdinaryDomestic\",\"net\":1234567}]}}").map TzGlobal.tzBusinessAmounts == some [some 222222]
-- provenance: statute (VAT Act Cap. 148 s. 5(1) 18 %, inclusive): 1,234,567 x 18/118 = 188,323
#guard (hh "2025" "\"consumption\":[{\"good\":\"other\",\"sub\":\"tzOrdinaryDomestic\",\"amount\":1234567,\"vatPaidCash\":true,\"vatMainlandDomestic\":true,\"imported\":false}]").map TzGlobal.tzBasketAmounts == some [some 188323]

-- provenance: statute (Cap. 332 First Schedule, dividends from a DSE-listed corporation 5 %): 1,234,567 x 0.05 = 61,728.35 -> 61,728
#guard (hh "2026" "\"incomes\":[{\"kind\":\"dividend\",\"amount\":1234567,\"sourceCountry\":\"TZ\",\"listed\":true,\"exchange\":\"DSE\"}]").map (fun g => (TzGlobal.divWht.run [] g []).map (·.due)) == some [61728]
-- provenance: statute (Cap. 332 First Schedule, interest withholding 10 %, final for individual deposit interest from a financial institution): 1,234,567 x 0.10 = 123,456.7 -> 123,456
#guard (hh "2026" "\"incomes\":[{\"kind\":\"interest\",\"amount\":1234567,\"payer\":\"bank\",\"instrument\":\"deposit\",\"business\":false}]").map (fun g => (TzGlobal.ResidentInterest.charges g).map (·.due)) == some [123456]
-- provenance: statute (Cap. 332 First Schedule, interest withholding 10 %, credited against the ordinary assessment): 1,234,567 x 0.10 = 123,456
#guard (hh "2026" "\"incomes\":[{\"kind\":\"interest\",\"amount\":1234567,\"payer\":\"company\",\"payerResident\":true,\"instrument\":\"loan\"}]").map (fun g => (TzGlobal.ResidentInterest.charges g).map (·.credit)) == some [0, 123456]
-- provenance: statute (Cap. 332 First Schedule, interest paid to a non-resident 10 %, final): 1,234,567 x 0.10 = 123,456
#guard (pg "{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"date\":\"2026-03-15\",\"id\":\"p\",\"taxResident\":false,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":0}],\"children\":[]},\"incomes\":[{\"kind\":\"interest\",\"amount\":1234567}]}").map (fun g => (TzGlobal.ResidentInterest.charges g).map (·.due)) == some [123456]

-- provenance: statute (Cap. 332 First Schedule para 4(b)(i)(bb) dividends 10 %, (b)(ii) interest 10 %, (b)(iv) royalties 15 %, (c)(i) services 15 % for non-residents)
#guard TzGlobal.wht.rules.map (·.rateBp) == [1000, 1000, 1500, 1500]

end TzGlobal.PinsO5C
