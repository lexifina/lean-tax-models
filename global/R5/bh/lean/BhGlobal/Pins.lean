import BhGlobal.Y2026.Model
import BhGlobal.Corporate

/-!
# BH 2026 exact-value pins (ltm-o7c, step 2)

Exact-value tests at inputs where each literal of the 2026 path listed in `probe/bh.survivors.tsv` changes the result.
Expected values are worked out by hand from the cited texts, not from the model's output.
-/

namespace BhGlobal.Pins
open TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

/-- a constituent entity: profit 12,345,678, payroll 2,345,679, tangible assets 3,456,789 -/
def co (rev : String) (y : Nat) (flags : String := "[]") : CanonGlobal :=
  gl s!"\{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":{y},\"entity\":\"company\",\"company\":\{\"profit\":12345678,\"payroll\":2345679,\"tangibleAssets\":3456789,\"flags\":{flags},\"mneGroupRevenueEur\":{rev}}}"

def dmtt (g : CanonGlobal) : List Int := (BhGlobal.dmttCharges g).map (fun c : Charge => c.due)

-- provenance: statute (LD 11/2024 art. 1 minimum rate 15 %, art. 9 (15 % - 0) x (income - SBIE), art. 10 with 2026 transition rates 9.4 % / 7.4 %: SBIE = (0.094 x 2345679 + 0.074 x 3456789) = 220493.826 + 255802.386 = 476296.212 -> 476296; 12345678 - 476296 = 11869382; 0.15 x 11869382 = 1780407.3 -> 1780407)
#guard dmtt (co "[800000000,800000000,0,0]" 2026) == [1780407]
-- provenance: statute (LD 11/2024 art. 3 C "equal or exceeds EUR 750 million ... at least two of the four": 750,000,000 in two years meets the test; same tax 1780407)
#guard dmtt (co "[750000000,750000000,0,0]" 2026) == [1780407]
-- provenance: statute (LD 11/2024 art. 3 C: 749,999,999 fails, so only one of the four years meets the test: no tax)
#guard dmtt (co "[749999999,750000000,0,0]" 2026) == []
-- provenance: statute (LD 11/2024 art. 9, 10, 2025 transition 9.6 % / 7.6 %: SBIE = 225185.184 + 262715.964 = 487901.148 -> 487901; 0.15 x (12345678 - 487901) = 0.15 x 11857777 = 1778666.55 -> 1778666)
#guard dmtt (co "[800000000,800000000,0,0]" 2025) == [1778666]
-- provenance: statute (LD 22/1979 art. 2 46 % covered tax > 15 % of income (LD 11/2024 art. 8 A ETR >= minimum rate): no top-up tax)
#guard dmtt (co "[800000000,800000000,0,0]" 2026 "[\"oil\"]") == []

def home (m : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"h\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}]},\"assets\":[\{\"kind\":\"home\",\"value\":100000,\"bhMunicipalFeeMonthly\":{m}}]}"
def muni (g : CanonGlobal) : List Int := (BhGlobal.Y2026.municipalFee26.run [] g []).map (fun c : Charge => c.due)

-- provenance: official-example (mun.gov.bh, municipal fees: "not less than 2 BHD and not more than 11 BHD" a month; 15 is above the maximum: 11 x 12 = 132)
#guard muni (home 15) == [132]
-- provenance: official-example (mun.gov.bh: monthly minimum 2 BHD; 1 is below it: 2 x 12 = 24)
#guard muni (home 1) == [24]
-- provenance: official-example (mun.gov.bh: 7 BHD a month lies inside 2 to 11: 7 x 12 = 84)
#guard muni (home 7) == [84]

def wage (w : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"w\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"w\",\"adults\":[\{\"age\":41,\"wages\":{w}}]}}"
def ssc (g : CanonGlobal) : List Int := (BhGlobal.Y2026.social26.run [] g []).map (fun c : Charge => c.due)

-- provenance: statute (DL 24/1976 art. 33(1) with Law 14/2022 art. 4: employer old-age 15 % in 2026; art. 47(1) injury 3 %; 0.15 x 12345 = 1851.75 -> 1851; 0.03 x 12345 = 370.35 -> 370)
#guard ssc (wage 12345) == [1851, 370]
-- provenance: statute (DL 24/1976 art. 17 ceiling BHD 4,000 a month = 48,000 a year: 0.15 x 48000 = 7200; 0.03 x 48000 = 1440)
#guard ssc (wage 60000) == [7200, 1440]

end BhGlobal.Pins
