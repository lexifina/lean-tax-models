import TaxKernel.Global2

/-!
# ID 9: PBB-P2 (Jakarta) (residential, individual, flat above Rp 650 m) (4100), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. (2026-11-23): Kepgub DKI 281/2025 and 339/2026, Pergub DKI 17/2024.
2025: RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years.
2026: RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years.
Parameters:
* PBB-P2 principal exemption by building type: flat: exempt to NJOP Rp 650 m; house: to Rp 2 bn (2025) -> flat: exempt to NJOP Rp 650 m; house: to Rp 2 bn (2026); Kepgub DKI 281/2025; Kepgub DKI 339/2026

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace IdGlobal.K4Attr9
open TaxKernel TaxKernel.Global

def name : String := "4100 PBB-P2 (Jakarta) flats in the middle band (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropAttrLevy :=
  [{ levy := { tax := "PBB-P2 (Jakarta) (residential, individual, flat above Rp 650 m)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential], .above .assessedValue 650000000, .atMost .assessedValue 2000000000], rate := { bands := [{ rateNum := 5 }], rateDen := 1000 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of 40 % (Pergub 17/2024) of the NJOP less the NJOPTKP of Rp 60 m; Kepgub DKI 281/2025 (from 8.4.2025) and 339/2026: the exemption of one object of an individual with a NIK reaches a landed house to NJOP Rp 2 bn but a flat (rusun) only to Rp 650 m" }, when := [.dwelling ["flat"]] }]

def family25 : Family := { propAttrFamily name levies25 with name := name }
def notes25 (g : CanonGlobal) : List String := propAttrNotes levies25 g

def levies26 : List PropAttrLevy :=
  [{ levy := { tax := "PBB-P2 (Jakarta) (residential, individual, flat above Rp 650 m)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential], .above .assessedValue 650000000, .atMost .assessedValue 2000000000], rate := { bands := [{ rateNum := 5 }], rateDen := 1000 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of 40 % (Pergub 17/2024) of the NJOP less the NJOPTKP of Rp 60 m; Kepgub DKI 281/2025 (from 8.4.2025) and 339/2026: the exemption of one object of an individual with a NIK reaches a landed house to NJOP Rp 2 bn but a flat (rusun) only to Rp 650 m" }, when := [.dwelling ["flat"]] }]

def family26 : Family := { propAttrFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := propAttrNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == [1880000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == [1880000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == [3880000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == [3880000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"house\"}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"house\"}}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\"}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\"}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\"}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"villa\"}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"villa\"}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"villa\"}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"villa\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":600000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":600000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2500000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2500000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000},\"property\":{\"assessedValue\":1000000000,\"use\":\"residential\",\"dwelling\":\"flat\"}}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end IdGlobal.K4Attr9
