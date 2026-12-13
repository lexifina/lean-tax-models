import EeGlobal.Y2026.Model
import EeGlobal.Corporate
import EeGlobal.Social
import EeGlobal.Y2026.PitLine
import EeGlobal.Y2026.Consumption
import EeGlobal.Y2026.Other
import EeGlobal.Property
import EeTax

/-! Exact-value pins (O7C, 13 Dec 2026) for literal sites listed in `the build tools`.
Every expected value is worked out by hand from the statute text named on the provenance line. -/

namespace EeGlobal.Pins
open TaxKernel TaxKernel.Global

-- provenance: statute (KMS § 19 (1) "40 000 eurot": turnover 40 001 > 40 000, so registration and VAT apply; 40 001 x 24 % > 0)
#guard EeGlobal.Consumption.vat.net { turnover := 40001, sales := [{ good := .other, net := 40001 }] } > 0

-- provenance: statute (KMS § 32 (1) "ümardatakse ülespoole ... täisprotsendini": taxable 1 000 of 3 000 = 33,33 % -> 34 % = 3 400 bp; financial supplies exempt, KMS § 16)
#guard EeGlobal.Consumption.vat.proRataLawBp [{ good := .other, net := 1000 }, { good := .financial, net := 2000 }] == 3400

-- provenance: statute (ATKEAS § 56 (1¹) "209,95 eurot 1000 sigareti", in force 1.1.2026: 1 000 000 sticks x 0,20995 = 209 950; ordinary 123,50 x 1 000 + 30 % x 1 = 123 500 < minimum)
#guard EeGlobal.Consumption.cigaretteDue2025 EeGlobal.Y2026.Consumption.cig26 { good := .cigarettes, amount := 1, quantity := 1000000000 } == 209950

-- provenance: statute (ATKEAS § 66 (1) 591, (6) 428, (7¹) 428 eurot 1000 liitri, law/rt_atkeas_129042026012.txt: 12 345 678 l x 0,591 = 7 296 295,698 -> 7 296 295; x 0,428 = 5 283 950,184 -> 5 283 950)
#guard EeGlobal.Y2026.Consumption.fuel26.map (fun r => r.dutyOn { good := r.good, amount := 1700, quantity := 12345678000 } {}) == [7296295, 5283950, 5283950]

def mvtSteps (i : Nat) : List (Int × Int) := ((EeGlobal.Other.mvt25[i]!).parts.head!).2.steps

-- provenance: statute (MSMS § 12 (1) 2) "118–150 ... 3 euroga, 151–200 ... 3,5 euroga ... 201 ja enam ... 4 euroga", law/rt_msms_114112025027.html: 201 g/km -> 33 x 300 + 50 x 350 + 1 x 400 = 27 800 cents)
#guard QtyTable.marginalNum (mvtSteps 1) 201 == 27800
-- provenance: statute (MSMS § 13 (1) N1 "205–250 ... 251–300 ... 301 ja enam": 301 g/km -> 46 x 300 + 50 x 350 + 1 x 400 = 31 700 cents)
#guard QtyTable.marginalNum (mvtSteps 7) 301 == 31700
-- provenance: statute (MSMS § 12 (1) 3) "2000-kilogrammist täismassi ületav iga kilogramm korrutatakse 0,40 euroga kuni summani 400 eurot": 3 001 kg -> 1 000 x 40 = 40 000 cents (cap reached at 3 000 kg))
#guard QtyTable.marginalNum (mvtSteps 2) 3001 == 40000
-- provenance: statute (MSMS § 12 (1) 3) OVC-HEV from 2 200 kg, cap 400: 3 201 kg -> 1 000 x 40 = 40 000 cents)
#guard QtyTable.marginalNum (mvtSteps 3) 3201 == 40000
-- provenance: statute (MSMS § 12 (1) 3) fully electric from 2 400 kg, cap 440: 3 501 kg -> 1 100 x 40 = 44 000 cents)
#guard QtyTable.marginalNum (mvtSteps 4) 3501 == 44000
-- provenance: statute (MSMS § 12 (1) 3) "kuni summani 400 eurot"; electric cap 440 = 1 100 kg x 0,40)
#guard (EeGlobal.Other.mvt25[2]!).maxAmount == 400 && (EeGlobal.Other.mvt25[3]!).maxAmount == 400 && (EeGlobal.Other.mvt25[4]!).maxAmount == 440

-- provenance: statute (KoPS § 66 (1) "sündinud enne 1983. aasta 1. jaanuari", § 7 (3) from the year after turning 18, § 9 (1) 2 %: in 2026 ages 19 and 43 pay, 44 (born 1982) and 18 do not)
#guard EeTax.defaultP2For 2026 19 == 200 && EeTax.defaultP2For 2026 43 == 200 && EeTax.defaultP2For 2026 44 == 0 && EeTax.defaultP2For 2026 18 == 0

-- provenance: statute (Maamaksuseadus § 5 (1) "0,1–2,0 protsenti", law/rt_maams_130062024005.xml: rate 2,0 % is inside the range; 80 000 x 2 % = 1 600)
#guard ((EeGlobal.Property.lfw4100P0.charges (EeGlobal.Property.lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"land\",\"value\":90000,\"assessed\":80000}],\"localRates\":{\"propertyTax\":{\"rate\":2.0,\"source\":\"worked case\",\"date\":\"2026-01-01\",\"municipality\":\"(case input)\"}}}")).map (·.due)) == [1600]

-- provenance: statute (TuMS § 4 (1) 22 %, § 50 (1) gross-up 22/78: dividends 78 000 -> base 100 000 -> 22 000)
#guard (match EeGlobal.Corporate.families with
  | f :: _ => (f.run [] { (default : CanonGlobal) with entity := .company, company := { (default : Company) with dividendsPaid := 78000 } } []).map (·.due)
  | [] => []) == [22000]

end EeGlobal.Pins
