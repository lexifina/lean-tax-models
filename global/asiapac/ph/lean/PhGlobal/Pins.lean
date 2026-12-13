import PhGlobal.Model
import PhGlobal.Y2026.Model
import PhGlobal.Y2026.FourPs
import PhGlobal.MF
import PhGlobal.CxeConcepts
import PhTax.Basic

/-!
# PH: exact-value pins for literals on the 2026 path (O4C, ltm-o4c, 13 Dec 2026)
Expected values are worked by hand from the quoted words of the held texts; arithmetic beside each guard.
Texts: SSS Circular 2024-006 (law/sss_circular_2024_006_business_employees.pdf, sha256 5edda2ad4cc3c745...),
SSS Circular 2024-008 (exchange/law/PH/sss-2024-008-X-22319424.pdf, sha256 bdbddf20a7a69a89...),
RA 11223 s.10 and IRR 10.2.b (PhilHealth), RA 9679 s.7 (law/ph_ra9679_sec007.md),
RA 11310 s.7 (law/ph_ra11310_sec007.md), NIRC s.24(B)(2).
The 2026 key runs the social schedules carried from 2025 (Y2026.carriedSocial), so the social pins use year 2025 inputs.
-/

namespace PhGlobal.Pins
open TaxKernel TaxKernel.Global Lean

private def gj (s : String) : Option CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => some g | .error _ => none)
  | .error _ => none
private def runF (f : Family) (s : String) : List Int :=
  match gj s with | some g => (f.run [] g []).map (·.due) | none => [-999]
private def hh (y : Nat) (adults : String) (extra : String := "") : String :=
  "{\"id\":\"t\",\"year\":" ++ toString y ++ ",\"entity\":\"household\",\"household\":{\"adults\":[" ++ adults ++ "]}" ++ extra ++ "}"
private def selfC (s : String) : List Int :=
  match gj s with | some g => (PhGlobal.MF.selfCharges g).map Charge.due | none => [-999]

-- PhilHealth employer share (RA 11223 s.10: "2025 5.00% P10,000.00 P100,000.00"; employer half = 2.5 %).
-- provenance: statute (RA 11223 s.10, ceiling P100,000/month: annual 1234567 -> 12 x 100000 x 2.5 % = 30000)
#guard runF PhGlobal.Social.fam0 (hh 2025 "{\"wages\":1234567}") == [30000]
-- provenance: statute (RA 11223 s.10, floor P10,000/month: 98765/12 = 8230 < 10000 -> 12 x 10000 x 2.5 % = 3000)
#guard runF PhGlobal.Social.fam0 (hh 2025 "{\"wages\":98765}") == [3000]
-- provenance: statute (RA 11223 s.10, between floor and ceiling: 456789 x 2.5 % = 11419.7 -> 11419)
#guard runF PhGlobal.Social.fam0 (hh 2025 "{\"wages\":456789}") == [11419]
-- provenance: statute (RA 11223 IRR 10.2.b, domestic worker below P5,000/month: employer pays the full 5 % of the P10,000 floor: 12 x 10000 x 5 % = 6000)
#guard runF PhGlobal.Social.fam0 (hh 2025 "{\"wages\":54321}" ",\"phPhilHealthDomestic\":true") == [6000]
-- provenance: statute (RA 11223 IRR 10.2.b, domestic worker at 5083/month (not below 5,000): ordinary employer half 12 x 10000 x 2.5 % = 3000)
#guard runF PhGlobal.Social.fam0 (hh 2025 "{\"wages\":61000}" ",\"phPhilHealthDomestic\":true") == [3000]

-- SSS employer, EC and WISP (SSS Circular 2024-006 schedule).
-- provenance: statute (Circ 2024-006, "14,250-14,749.99 -> 14,500, EC 10": 176999/12 = 14749.9; ER 10 % x 14500 x 12 = 17400; EC 10 x 12 = 120)
#guard runF PhGlobal.Social.sssF (hh 2025 "{\"wages\":176999}") == [17400, 120]
-- provenance: statute (Circ 2024-006, "14,750-15,249.99 -> 15,000, ER 1,500, EC 30": 177000/12 = 14750; 1500 x 12 = 18000; 30 x 12 = 360)
#guard runF PhGlobal.Social.sssF (hh 2025 "{\"wages\":177000}") == [18000, 360]
-- provenance: statute (Circ 2024-006, "20,250-20,749.99 -> 20,000 + WISP 500": 246000/12 = 20500; ER 2000 x 12 = 24000; WISP ER 50 x 12 = 600; EC 360)
#guard runF PhGlobal.Social.sssF (hh 2025 "{\"wages\":246000}") == [24000, 600, 360]
-- provenance: statute (Circ 2024-006, "BELOW 5,250 -> 5,000, ER 500, EC 10": 62999/12 = 5249.9; 500 x 12 = 6000; EC 120)
#guard runF PhGlobal.Social.sssF (hh 2025 "{\"wages\":62999}") == [6000, 120]
-- provenance: statute (Circ 2024-006, "34,750-Over -> 20,000+15,000": ER 2000 x 12 = 24000; WISP ER 1500 x 12 = 18000; EC 360)
#guard runF PhGlobal.Social.sssF (hh 2025 "{\"wages\":555555}") == [24000, 18000, 360]

-- Pag-IBIG employer (RA 9679 s.7, employer 2 %, monthly compensation ceiling P10,000 as modelled; the HDMF circular setting it is not held here).
-- provenance: statute (RA 9679 s.7: 98765 x 2 % = 1975.3 -> 1975)
#guard runF PhGlobal.Social.pagibigF (hh 2025 "{\"wages\":98765}") == [1975]
-- provenance: statute (RA 9679 s.7, ceiling: 12 x 10000 x 2 % = 2400)
#guard runF PhGlobal.Social.pagibigF (hh 2025 "{\"wages\":456789}") == [2400]

-- Self-employed SSS and PhilHealth, 2026 key (SSS Circular 2024-008; RA 11223 s.10).
-- provenance: statute (Circ 2024-008, "8,250-8,749.99 -> 8,500, 1,275+10=1,285": 102000/12 = 8500; 12 x 1285 = 15420; PhilHealth floor 12 x 10000 x 5 % = 6000)
#guard selfC (hh 2026 "{\"selfEmployment\":102000}") == [15420, 6000]
-- provenance: statute (Circ 2024-008, "14,750-15,249.99 -> 15,000, 2,250+30=2,280": 12 x 2280 = 27360; PhilHealth 180000 x 5 % = 9000)
#guard selfC (hh 2026 "{\"selfEmployment\":180000}") == [27360, 9000]
-- provenance: statute (Circ 2024-008, top credit 35,000 incl. WISP: 12 x (5250 + 30) = 63360; PhilHealth ceiling 12 x 100000 x 5 % = 60000)
#guard selfC (hh 2026 "{\"selfEmployment\":1500000}") == [63360, 60000]
-- provenance: statute (Circ 2024-008, lowest credit 5,000: 12 x (750 + 10) = 9120; PhilHealth floor 6000)
#guard selfC (hh 2026 "{\"selfEmployment\":60000}") == [9120, 6000]
-- provenance: statute (RA 11199 ss.9/9-A compulsory coverage age limit 60 as modelled (text not held here): at age 61 no SSS line; PhilHealth 180000 x 5 % = 9000)
#guard selfC (hh 2026 "{\"selfEmployment\":180000,\"age\":61}") == [9000]

-- Monthly helpers (PhTax.Basic).
-- provenance: statute (RA 11223 s.10, 2.5 % employer half: 10001 x 2.5 % = 250.0 -> 250; 100001 capped at 100000 -> 2500; 9999 floored at 10000 -> 250)
#guard (PhTax.philhealthMonth 10001, PhTax.philhealthMonth 100001, PhTax.philhealthMonth 9999) == (250, 2500, 250)
-- provenance: statute (RA 9679 s.7, "1% if not more than P1,500", 2 % above, ceiling 10000: 1501 -> 30; 10001 -> 200; 1499 -> 15)
#guard (PhTax.pagibigMonth 1501, PhTax.pagibigMonth 10001, PhTax.pagibigMonth 1499) == (30, 200, 15)
-- provenance: statute (Circ 2024-006: 35749 in "34,750-Over" -> 1750; 4999 "BELOW 5,250" -> 250)
#guard (PhTax.sssMonth 35749, PhTax.sssMonth 4999) == (1750, 250)
-- provenance: statute (NIRC s.24(B)(2), final tax on dividends 10 % = 1000 bp)
#guard PhTax.dividendRate == 1000

-- 4Ps education grant (RA 11310 s.7: P300 elementary, P500 junior high, P700 senior high, x 10 months).
-- provenance: statute (RA 11310 s.7, age bands 3-11 / 12-15 / 16-18, edges 2 and 19 outside: x 10 months)
#guard [2,3,11,12,15,16,18,19].map PhGlobal.Y2026.FourPs.eduGrantForAge == [0,3000,3000,5000,5000,7000,7000,0]

-- Corporate concepts, 2026 key (CxeConcepts.params26).
private def co26 (extra : String) : String := "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\"" ++ extra ++ ",\"company\":{\"turnover\":287500000,\"profit\":57500000,\"employees\":50,\"payroll\":57500000"
private def dd26 (s : String) : Int × Int × Bool :=
  match gj s with | some g => PhGlobal.CxeConcepts.deltas PhGlobal.CxeConcepts.params26 g | none => (-1, -1, false)
-- provenance: statute (RA 9856 s.10, "at least 90 %" distributed: 9000 bp of profit 57500000 = 51750000 deducted)
#guard (dd26 (co26 ",\"entityKind\":\"reit\"" ++ ",\"distributedBp\":9000}}")).1 == 51750000
-- provenance: statute (RA 9856 s.10, 89.99 % distributed is below the 90 % minimum: no deduction)
#guard (dd26 (co26 ",\"entityKind\":\"reit\"" ++ ",\"distributedBp\":8999}}")).1 == 0
-- provenance: property (distributed share capped at 100 % (10000 bp): 10001 bp -> whole profit 57500000)
#guard (dd26 (co26 ",\"entityKind\":\"reit\"" ++ ",\"distributedBp\":10001}}")).1 == 57500000
-- provenance: statute (NIRC s.34(H)(1), "5 %" of taxable income before the deduction: (57500000 + 8625000) x 5 % = 3306250; added back 8625000 - 3306250 = 5318750)
#guard (dd26 (co26 "" ++ ",\"charitableDonations\":8625000}}")).2.1 == 5318750

-- Motor Vehicle User's Charge (RA 8794 s.3: "GVW Up to 1,600 kgs. P800 / more than 1,600 kgs. 2,300 kgs. 1,800 / more than 2,300 kgs. 4,000", plus "one hundred percent (100%)" from the fourth year).
private def veh (kg : Nat) : List Int :=
  match gj ("{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"assets\":[{\"kind\":\"vehicle\",\"vehicleKind\":\"car\",\"value\":1000000,\"massKg\":" ++ toString kg ++ ",\"firstRegYear\":2010}]}") with
  | some g => (vehicleTaxCharges PhGlobal.Consumption.phMvuc g (firstOnly := true)).map Charge.due | none => [-999]
-- provenance: statute (RA 8794 s.3, band edges: 1600 kg -> 800 x 2 = 1600; 1601 and 2300 kg -> 1800 x 2 = 3600; 2301 kg -> 4000 x 2 = 8000)
#guard [1600, 1601, 2300, 2301].map veh == [[1600], [3600], [3600], [8000]]

-- Estate and donor's tax (NIRC s.84 and s.99(A) as amended by RA 10963 ss.22, 24: "six percent (6%)"; s.86(A)(1) P5,000,000 standard deduction; s.99(A) "in excess of Two hundred fifty thousand pesos (P250,000)").
-- provenance: statute (NIRC s.84/86(A)(1): (12345678 - 5000000) x 6 % = 440740.68 -> 440740)
#guard (PhGlobal.Transfers.inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 12345678, relation := .child }] } []).map (·.due) == [440740]
-- provenance: statute (NIRC s.99(A): (1234567 - 250000) x 6 % = 59074.02 -> 59074)
#guard (PhGlobal.Transfers.inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 1234567, relation := .child }] } []).map (·.due) == [59074]
-- provenance: statute (NIRC s.24(B)(2), final tax on dividends "ten percent (10%)": 123457 x 10 % = 12345.7 -> 12345)
#guard (PhGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 123457 }] } []).map (·.due) == [12345]

end PhGlobal.Pins
