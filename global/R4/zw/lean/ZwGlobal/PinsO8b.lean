import ZwGlobal.Model
import ZwGlobal.Y2026.Model
import ZwGlobal.MF
import ZwGlobal.Pension
import ZwGlobal.Stamp
import ZwGlobal.Gaming

/-! # ZW pins (O8b): exact-value tests of literal sites (expected values from the statute and hand arithmetic) -/

namespace ZwGlobal.PinsO8b
open Lean TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def dm : DatedModel := ZwGlobal.Gaming.dated (ZwGlobal.Stamp.dated (ZwGlobal.Pension.dated ZwGlobal.MF.dated))

def famDues (y : Nat) (pre : String) (g : CanonGlobal) : List Int :=
  match dm.forYear y with
  | some m => (m.families.filter (fun f => f.name.startsWith pre)).flatMap (fun f => (f.run [] g []).map (·.due))
  | none => []

def stampDues (y : Nat) (g : CanonGlobal) : List Int :=
  match dm.forYear y with
  | some m => (m.families.filter (fun f => f.isFamily ZwGlobal.stampImmovable)).flatMap (fun f => (f.run [] g []).map (·.due))
  | none => []

def veh (mass : Nat) (fx : Bool) : CanonGlobal :=
  gl s!"\{\"id\": \"v\", \"schema\": \"global/2.0\", \"household\": \{\"id\": \"v\", \"year\": 2025, \"adults\": [\{\"age\": 40, \"wages\": 100000}]}, \"assets\": [\{\"kind\": \"vehicle\", \"value\": 1, \"massKg\": {mass}}]{if fx then ", \"fxRates\": {\"USD\": 1}" else ""}}"

def zin (mass : Nat) : List Int := (ZwGlobal.zinara.run [] (veh mass true) []).map (·.due)

def home (p : Int) : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := p }] }

-- provenance: statute (Finance Act [Chapter 23:04] s. 17 (b), consolidation R4/fetch/zw8/zw_4235.txt: resident shareholders' tax 15 % on any other dividend: 1,234,567 x 15 % = 185,185.05 -> 185,185)
#guard ((ZwGlobal.rst.run [] ({ id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1234567 }] } : CanonGlobal) []).map (·.due)) == [185185]

-- provenance: statute (Finance Act Schedule Item 6 (1), R4/fetch/zw8/zw_4235.txt l. 2225-2250 sha256 866b5eb6e3086374: «for every $100 or part thereof» 0,70 to 5,000; 3,00 to 15,000; 5,00 to 100,000; 6,00 above. 123,457 unrounded: 35 + 300 + 4,250 + 23,457 x 6 % = 1,407.42 -> 5,992.42 -> 5,992)
#guard ((ZwGlobal.stampImmovable.run [] (home 123457) []).map (·.due)) == [5992]
-- provenance: statute (same Item 6 (1), «or part thereof»: 123,457 counted as 123,500: 35 + 300 + 4,250 + 23,500 x 6 % = 1,410 -> 5,995)
#guard stampDues 2026 (home 123457) == [5995]
-- provenance: statute (same Item 6 (1): 5,001 counted as 5,100: 5,000 x 0,70 % = 35 + 100 x 3 % = 3 -> 38)
#guard stampDues 2026 (home 5001) == [38]
-- provenance: statute (same Item 6 (1) unrounded: 5,001 -> 35 + 1 x 3 % = 35.03 -> 35)
#guard ((ZwGlobal.stampImmovable.run [] (home 5001) []).map (·.due)) == [35]
-- provenance: statute (same Item 6 (1): 15,001 counted as 15,100: 35 + 300 + 100 x 5 % = 5 -> 340)
#guard stampDues 2026 (home 15001) == [340]
-- provenance: statute (same Item 6 (1): 100,001 counted as 100,100: 35 + 300 + 4,250 + 100 x 6 % = 6 -> 4,591)
#guard stampDues 2026 (home 100001) == [4591]

-- provenance: statute (SI 67 of 2024 Third Schedule Part II, 12-month licence by net mass, R4/fetch/p17/zw_si67_2024_veritas.pdf sha256 c38a63dd030dd26a; SI 10 of 2026 replaces Part I only: 2,250 kg 150; 3,000 180; 3,750 360; 4,250 450; 5,000 540; 5,750 600; 6,250 630; 7,000 720; 7,750 780; 9,250 840; 10,000 900; 10,750 1,200; above 1,800; in US$ at fx 1)
#guard [2250, 2251, 3000, 3001, 3750, 3751, 4250, 4251, 5000, 5001, 5750, 5751, 6250, 6251, 7000, 7001, 7750, 7751, 9250, 9251, 10000, 10001, 10750, 10751].flatMap zin ==
  [150, 180, 180, 360, 360, 450, 450, 540, 540, 600, 600, 630, 630, 720, 720, 780, 780, 840, 840, 900, 900, 1200, 1200, 1800]
-- provenance: statute (same table, above 10,750 kg US$ 1,800, converted at the RBZ USD mid-rate 26.9502 of 1 Jul 2025 (R4/fetch/p19/zw_rbz_rates_20250701_wb20250822114844.pdf sha256 2eec8d10ebfbb4bf): 1,800 x 26.9502 = 48,510.36 -> 48,510)
#guard ((ZwGlobal.zinara.run [] (veh 10751 false) []).map (·.due)) == [48510]

-- provenance: statute (Finance Act 7/2025 s. 9 (Finance Act s. 22M(a)) from 1 Jan 2026: «at the rate of twenty per centum of each dollar of the gross monthly takings»: 1,234,567 x 20 % = 246,913.4 -> 246,913)
#guard famDues 2026 "5120" (gl "{\"id\":\"g\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":1000}]},\"gambling\":[{\"kind\":\"betting\",\"stakes\":1234567,\"role\":\"operator\"}]}") == [246913]
-- provenance: statute (Finance (No. 2) Act 7/2024 s. 6 (Finance Act s. 22M(a)) for 2025: 3 %: 1,234,567 x 3 % = 37,037.01 -> 37,037)
#guard famDues 2025 "5120" (gl "{\"id\":\"g\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":1000}]},\"gambling\":[{\"kind\":\"betting\",\"stakes\":1234567,\"role\":\"operator\"}]}") == [37037]

-- provenance: statute (Income Tax Act [Chapter 23:06] Third Schedule para. 6(h), R4/fetch/zw8/zw_4233.txt l. 9913 sha256 5e4c4faccc2f401f: «attained the age of 55 years»: age 55 -> 12,345 exempt)
#guard ZwGlobal.Pension.exemption { pension := 12345 } (Json.mkObj [(TaxKernel.K.«ageBeforeAssessmentYear».name, toJson (55 : Nat)), (TaxKernel.K.«pensionFromFundOrRevenue».name, toJson (12345 : Int))]) == 12345
-- provenance: statute (same para. 6(h): age 54 -> nothing exempt)
#guard ZwGlobal.Pension.exemption { pension := 12345 } (Json.mkObj [(TaxKernel.K.«ageBeforeAssessmentYear».name, toJson (54 : Nat)), (TaxKernel.K.«pensionFromFundOrRevenue».name, toJson (12345 : Int))]) == 0

def cgInput : CanonGlobal := gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"capitalGains\":1234567,\"household\":{\"id\":\"c\",\"year\":2026,\"capitalGains\":1234567,\"adults\":[{\"age\":40,\"wages\":1000}]}}"
-- provenance: statute (Finance Act [Chapter 23:04] s. 38 (b), law/zw_chapters_23-04-finance_sec-038_gl_e53ef2ee.md: «$ 0.20 for each dollar of the capital gain»: 1,234,567 x 20 % = 246,913.4 -> 246,913)
#guard ((ZwGlobal.Y2026.capitalGainsTax26.run [] cgInput []).map (·.due)) == [246913]

end ZwGlobal.PinsO8b
