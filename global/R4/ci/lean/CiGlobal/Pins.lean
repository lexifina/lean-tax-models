import CiGlobal.Model
import CiGlobal.Y2026.Model
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the
Code général des impôts de Côte d'Ivoire, édition 2025 (DGI, cgici.com V2025; held copy
global/R4/fetch/ci8/cgi2025_cgici.txt, sha256 f1ca312bd60739a8...), décret 2020-308 (RSTI), and the
figures quoted in Params/Social/Other docstrings. Inputs are large and non-round. -/
namespace CiGlobal.Pins
open TaxKernel TaxKernel.Global Lean
private def gj (s : String) : Option CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => some g | .error _ => none)
  | .error _ => none
private def fr (f : Family) (s : String) : List Int := match gj s with | some g => (f.run [] g []).map (·.due) | none => [-999]
private def famRun (m : GlobalModel) (n : String) (s : String) : List Int :=
  match gj s, m.families.find? (·.name == n) with
  | some g, some f => (f.run [] g []).map (·.due)
  | none, _ => [-999]
  | _, none => [-998]
private def veh (hp y : Nat) (moto : Bool) : String := "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":5000000,\"fiscalHp\":" ++ toString hp ++ ",\"firstRegYear\":" ++ toString y ++ (if moto then ",\"vehicleKind\":\"motorcycle\"" else "") ++ "}]}"
private def cig (yr : Nat) (good : String) (a q : Nat) : String := "{\"id\":\"t\",\"year\":" ++ toString yr ++ ",\"household\":{\"id\":\"t\",\"year\":" ++ toString yr ++ ",\"adults\":[{}]},\"consumption\":[{\"good\":\"" ++ good ++ "\",\"sub\":\"statutoryExciseValue\",\"amount\":" ++ toString a ++ ",\"quantity\":" ++ toString q ++ ",\"imported\":false}]}"
private def rsti (s : String) : String := "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[" ++ s ++ "]}}"

-- provenance: statute (CGI art.915-917 vignette: "jusqu'à 4 ans" / "de 5 à 10 ans" / "plus de 10 ans"; 11 CV band 49 000 / 36 750 / 30 000; year 2025, age = 2025 - first registration)
#guard [0,1,2,3,4,5,6,9,10,11].map (fun y => fr CiGlobal.vignette (veh 11 (2025 - y) false)) ==
  [[49000],[49000],[49000],[49000],[49000],[36750],[36750],[36750],[36750],[30000]]
-- provenance: statute (CGI art.915-917, car up to 4 years: 2-4 CV 19 000; 5-7 CV 35 000; 8-11 CV 49 000; 12-15 CV 96 000; 16 CV+ 250 000)
#guard [4,5,7,8,11,12,15,16].map (fun h => fr CiGlobal.vignette (veh h 2025 false)) ==
  [[19000],[35000],[35000],[49000],[49000],[96000],[96000],[250000]]
-- provenance: statute (CGI art.915-917, car 5-10 years: 14 250 / 26 250 / 36 750 / 72 000 / 142 500)
#guard [4,5,7,8,11,12,15,16].map (fun h => fr CiGlobal.vignette (veh h 2019 false)) ==
  [[14250],[26250],[26250],[36750],[36750],[72000],[72000],[142500]]
-- provenance: statute (CGI art.915-917, car over 10 years: 13 500 / 25 000 / 30 000 / 40 000 / 80 000)
#guard [4,5,7,8,11,12,15,16].map (fun h => fr CiGlobal.vignette (veh h 2014 false)) ==
  [[13500],[25000],[25000],[30000],[30000],[40000],[40000],[80000]]
-- provenance: statute (CGI art.915-917, 16 CV+ at 2 and 4 years: band "de 2 à 4 ans" 190 000)
#guard [2,4].map (fun y => fr CiGlobal.vignette (veh 16 (2025 - y) false)) == [[190000],[190000]]
-- provenance: statute (CGI art.915-917, motorcycles: 1 CV 5 000 / 3 750 / 3 500; 2 CV+ 12 000 / 9 000 / 6 000)
#guard [1,2].map (fun h => [2025,2019,2014].map fun y => fr CiGlobal.vignette (veh h y true)) ==
  [[[5000],[3750],[3500]],[[12000],[9000],[6000]]]

-- provenance: statute (CGI art.418, cigarettes 70 %, minimum 20 000 F per 1 000 units: 24 691 358 * 0.70 = 17 283 950.6 -> 17 283 950; 1 234 567 890 units * 20 000 / 1 000 000 = 24 691 357.78 > 24 691 357 -> floor branch, no ad valorem row)
#guard fr CiGlobal.excise (cig 2025 "cigarettes" 24691358 1234567890) == [17283950]
#guard fr CiGlobal.excise (cig 2025 "cigarettes" 24691357 1234567890) == []
-- provenance: statute (same rule, 2026 key)
#guard famRun CiGlobal.Y2026.model "5121 Taxe spécifique sur les boissons et les tabacs" (cig 2026 "cigarettes" 24691358 1234567890) == [17283950]
#guard famRun CiGlobal.Y2026.model "5121 Taxe spécifique sur les boissons et les tabacs" (cig 2026 "cigarettes" 24691357 1234567890) == []
-- provenance: statute (CGI art.418 "4- Bières et cidres : 17 %": 123 456 789 * 0.17 = 20 987 654.13 -> 20 987 654)
#guard famRun CiGlobal.Y2026.model "5121 Taxe spécifique sur les boissons et les tabacs" (cig 2026 "beer" 123456789 1000) == [20987654]
-- provenance: statute (CGI art.418-419 consumer route, price 123 456 789 inclusive of TVA 18 % and excise r: due = A*r/(1.18*(1+r)), rounded down: beer 17 % -> 15 201 835.5; wine 35 % -> 27 124 843.8; non-alcoholic 14 % -> 12 848 610.2; tabacs 57 % -> 37 984 653.9; spirits <35° 40 % -> 29 892 684.9, >=35° 45 % -> 32 469 640.6)
#guard [Good.beer, .wine, .nonAlcoholic, .cigarettes].map (fun gd => (R4.exciseCharges CiGlobal.accises [{ good := gd, amount := 123456789, quantity := 1000 }] []).map (·.due)) ==
  [[15201835],[27124843],[12848610],[37984653]]
#guard [3499, 3500].map (fun a => (R4.exciseCharges CiGlobal.accises [{ good := .spirits, amount := 123456789, quantity := 1000, abvBp := a }] []).map (·.due)) ==
  [[29892684],[32469640]]
-- provenance: statute (CGI art.418: "17 %", "35 %", "moins de 35° d'alcool : 40 %", "35° d'alcool et plus : 45 %"; tabacs 57 % + art.1085 7 % + art.1133 6 % = 70 %, as quoted in Consumption.lean)
#guard [CiGlobal.statutoryExciseRate { good := .beer, amount := 0 }, CiGlobal.statutoryExciseRate { good := .wine, amount := 0 },
  CiGlobal.statutoryExciseRate { good := .spirits, amount := 0, abvBp := 3499 }, CiGlobal.statutoryExciseRate { good := .spirits, amount := 0, abvBp := 3500 },
  CiGlobal.statutoryExciseRate { good := .cigarettes, amount := 0 }] == [some 1700, some 3500, some 4000, some 4500, some 7000]
-- provenance: statute (CGI art.359 TVA 18 % normal, 9 % petroleum products; embedded share of 1 234 567 800: *18/118 = 188 323 901.6 -> 188 323 901; *9/109 = 101 936 790.8 -> 101 936 790)
#guard CiGlobal.vatX.embedded { good := .other, amount := 1234567800 } == 188323901
#guard CiGlobal.vatX.embedded { good := .petrol, amount := 1234567800 } == 101936790

-- provenance: statute (décret 2020-308 art.6 "12%" up to the ceiling, "9%" on the excess; arrêté 2020-065 art.4-5 floors artisans 45 000, commerçants 30 000, ceiling 180 000: merchant 200 000 x 7 months = (180 000*12 % + 20 000*9 %)*7 = (21 600+1 800)*7 = 163 800; artisan floor 45 000*12 %*12 = 64 800; merchant floor 30 000*12 %*12 = 43 200; 13 months is not a valid month count -> no row)
#guard fr CiGlobal.rstiDeclared (rsti "{\"rstiCategory\":\"merchant\",\"rstiDeclaredMonthlyIncome\":200000,\"rstiAffiliationMonths\":7}") == [163800]
#guard fr CiGlobal.rstiDeclared (rsti "{\"rstiCategory\":\"artisan\",\"rstiAffiliationMonths\":12}") == [64800]
#guard fr CiGlobal.rstiDeclared (rsti "{\"rstiCategory\":\"merchant\",\"rstiAffiliationMonths\":12}") == [43200]
#guard fr CiGlobal.rstiDeclared (rsti "{\"rstiCategory\":\"merchant\",\"rstiDeclaredMonthlyIncome\":200000,\"rstiAffiliationMonths\":13}") == []

-- provenance: statute (CGI art.158 "fixé à 9 % de la valeur locative": 1 234 567 * 9 % = 111 111.03 -> 111 111)
#guard (CiGlobal.ipfLet.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 0, annualValue := 1234567 }] } []).map (·.due) == [111111]
-- provenance: statute (CGI art.193 "Particuliers : 13,5 %": 1 234 567 * 13.5 % = 166 666.5 -> 166 666)
#guard (CiGlobal.ircInt.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1234567 }] } []).map (·.due) == [166666]

-- provenance: statute (CGI art.73 / 71 bis / 39: up to 5 000 000 none; 5 000 001*4 % = 200 000.04 -> 200 000; 50 000 000*5 % = 2 500 000; art.71 bis 6 %: 50 000 001*6 % = 3 000 000.06 -> 3 000 000, 200 000 000*6 % = 12 000 000; above 200 000 000 IMF 0,5 % min 3 000 000 max 35 000 000: 200 000 001 -> 3 000 000, 9 876 543 210 -> 35 000 000, 1 234 567 890*0.5 % = 6 172 839.45 -> 6 172 839)
#guard [CiTax.businessTax 0 5000000 true, CiTax.businessTax 0 5000001 true, CiTax.businessTax 0 50000000 false,
  CiTax.businessTax 0 50000001 false, CiTax.businessTax 0 200000000 false, CiTax.businessTax 0 200000001 false,
  CiTax.businessTax 0 9876543210 false, CiTax.businessTax 0 1234567890 false] ==
  [0, 200000, 2500000, 3000000, 12000000, 3000000, 35000000, 6172839]
-- provenance: statute (CNPS pension 6,3 % employee, ceiling 3 375 000 / month, floor SMIG 75 000: 3 375 000*6.3 %*12 = 2 551 500; 75 000*6.3 %*12 = 56 700)
#guard CiTax.cnpsYear 48000000 == 2551500
#guard CiTax.cnpsYear 600000 == 56700
-- provenance: statute (CGI art.77 quoted in CiTax/Basic.lean: pension of a person over 70 taxed on 25 %: 5 702 400 at age 70 -> 1 425 600 at age 71 = 5 702 400 / 4)
#guard (CiTax.out { id := "h", adults := [{ age := 71, pension := 30000000 }] }).incomeTax == 1425600
#guard (CiTax.out { id := "h", adults := [{ age := 70, pension := 30000000 }] }).incomeTax == 5702400

-- provenance: statute (CGI art.51 "25 %" (30 % telecom/ICT/gambling), base rounded down to 100 F: 123 456 700*25 % = 30 864 175, *30 % = 37 037 010; after loss 23 456 789: base 100 000 000 -> 25 000 000 / 30 000 000; art.39 IMF 0,5 % min 3 000 000 max 35 000 000: 9 876 543 210 -> 35 000 000, 1 234 567 890 -> 6 172 839)
#guard R4.corpTax CiGlobal.citR CiGlobal.minT { profit := 123456789, turnover := 0, lossesForward := 0 } 100 == 30864175
#guard R4.corpTax CiGlobal.citS0 CiGlobal.minS0 { profit := 123456789, turnover := 0, lossesForward := 0 } 100 == 37037010
#guard R4.corpTax CiGlobal.citR CiGlobal.minT { profit := 123456789, turnover := 0, lossesForward := 23456789 } 100 == 25000000
#guard R4.corpTax CiGlobal.citS0 CiGlobal.minS0 { profit := 123456789, turnover := 0, lossesForward := 23456789 } 100 == 30000000
#guard R4.corpTax CiGlobal.citS1 CiGlobal.minS1 { profit := 123456789, turnover := 0, lossesForward := 23456789 } 100 == 25000000
#guard R4.corpTax CiGlobal.citS2 CiGlobal.minS2 { profit := 123456789, turnover := 0, lossesForward := 23456789 } 100 == 25000000
#guard R4.corpTax CiGlobal.citS3 CiGlobal.minS3 { profit := 123456789, turnover := 0, lossesForward := 23456789 } 100 == 25000000
#guard R4.corpTax CiGlobal.citR CiGlobal.minT { profit := 0, turnover := 9876543210, lossesForward := 0 } 100 == 35000000
#guard R4.corpTax CiGlobal.citR CiGlobal.minT { profit := 0, turnover := 1234567890, lossesForward := 0 } 100 == 6172839
-- provenance: statute (CGI art.39 sector IMF: S1 banks/insurers 0,15 % min 3 000 000: 12 345 678 900*0.15 % = 18 518 518.35; S2 0,10 % min 500 000: 1 234 567 890 -> 1 234 567, 123 456 789 -> 123 456 < 500 000 -> 500 000; S3 0,10 % min 3 000 000: 12 345 678 900 -> 12 345 678, 123 456 789 -> 3 000 000; cap 35 000 000 for all)
#guard R4.corpTax CiGlobal.citS1 CiGlobal.minS1 { profit := 0, turnover := 12345678900, lossesForward := 0 } 100 == 18518518
#guard R4.corpTax CiGlobal.citS1 CiGlobal.minS1 { profit := 0, turnover := 29876543210, lossesForward := 0 } 100 == 35000000
#guard R4.corpTax CiGlobal.citS2 CiGlobal.minS2 { profit := 0, turnover := 1234567890, lossesForward := 0 } 100 == 1234567
#guard R4.corpTax CiGlobal.citS2 CiGlobal.minS2 { profit := 0, turnover := 39876543210, lossesForward := 0 } 100 == 35000000
#guard R4.corpTax CiGlobal.citS2 CiGlobal.minS2 { profit := 0, turnover := 123456789, lossesForward := 0 } 100 == 500000
#guard R4.corpTax CiGlobal.citS3 CiGlobal.minS3 { profit := 0, turnover := 123456789, lossesForward := 0 } 100 == 3000000
#guard R4.corpTax CiGlobal.citS3 CiGlobal.minS3 { profit := 0, turnover := 12345678900, lossesForward := 0 } 100 == 12345678
#guard R4.corpTax CiGlobal.citS3 CiGlobal.minS3 { profit := 0, turnover := 39876543210, lossesForward := 0 } 100 == 35000000

-- provenance: statute (Params docstring: CNPS ceiling 3 375 000 / month; SMIG 75 000; child age limit 18)
#guard CiTax.pensionCeilingMonthly == 3375000
#guard CiTax.smigMonthly == 75000
#guard CiTax.childAgeLimit == 18
end CiGlobal.Pins
