import TaxKernel.Global2

/-!
# ID 9: PBB-P2 (Jakarta) (4100), generated (2026-11-23)

Kind `flat_on_base`, input `property`. (2026-11-23): Perda DKI Jakarta 1/2024; Pergub DKI 17/2024; Kepgub DKI 281/2025 and 339/2026.
2025: RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years.
2026: RW2: share of NJOP (art. 33(6) Perda 1/2024) fixed by Pergub DKI 17/2024 (30.5.2024): 40 % of NJOP after NJOPTKP for residential (hunian), 60 % for non-residential and vacant land; no later Pergub on the percentage found in the DDTC and JDIH Jakarta listings (text itself not read), so the same in 2025 and 2026. Principal relief: 2025 Kepgub 281/2025 (effective 8.4.2025): 100 % exemption of the principal for an individual with NIK, one object (the highest NJOP that qualifies), landed house NJOP up to Rp 2 bn, flat up to Rp 650 m; others 50 % reduction for objects whose 2024 SPPT was Rp 0; 2026 Kepgub 339/2026 (Okezone 9.5.2026): full principal exemption on the same two thresholds. Effective rate on a qualifying home is therefore nil in both years.
Parameters:
* PBB-P2 Jakarta rate: 0.5 (2025) -> 0.5 (2026); Perda DKI 1/2024 art. 34(1)
* principal exemption: house NJOP threshold, individual with NIK, one object (Rp): 0.5 (2025) -> 0.5 (2026); Kepgub DKI 281/2025; Kepgub DKI 339/2026
* PBB-P2 Jakarta rate: 0.5 (2025) -> 0.5 (2026); Perda DKI 1/2024 art. 34(1)
* PBB-P2 Jakarta rate: 0.5 (2025) -> 0.5 (2026); Perda DKI 1/2024 art. 34(1)
* PBB-P2 Jakarta rate: 0.5 (2025) -> 0.5 (2026); Perda DKI 1/2024 art. 34(1)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace IdGlobal.Y3Property9
open TaxKernel TaxKernel.Global

def name : String := "4100 PBB-P2 (Jakarta) (Y3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "PBB-P2 (Jakarta) (residential, individual)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential], .above .assessedValue 2000000000], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m is 40 % x NJOP less Rp 24 m. Principal exemption (Kepgub DKI 281/2025 and 339/2026): an individual with a NIK pays nothing on one landed house with NJOP up to Rp 2 bn or one flat with NJOP up to Rp 650 m" },
   { tax := "PBB-P2 (Jakarta) (non-residential and vacant land, individual)", base := .assessedValue, ratioNum := 60, ratioDen := 100, exempt := 36000000, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m at 60 % is 60 % x NJOP less Rp 36 m" },
   { tax := "PBB-P2 (Jakarta) (residential, company)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .company, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m is 40 % x NJOP less Rp 24 m" },
   { tax := "PBB-P2 (Jakarta) (non-residential and vacant land, company)", base := .assessedValue, ratioNum := 60, ratioDen := 100, exempt := 36000000, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .company, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m at 60 % is 60 % x NJOP less Rp 36 m" }]
def levies26 : List PropertyLevy :=
  [{ tax := "PBB-P2 (Jakarta) (residential, individual)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential], .above .assessedValue 2000000000], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m is 40 % x NJOP less Rp 24 m. Principal exemption (Kepgub DKI 281/2025 and 339/2026): an individual with a NIK pays nothing on one landed house with NJOP up to Rp 2 bn or one flat with NJOP up to Rp 650 m" },
   { tax := "PBB-P2 (Jakarta) (non-residential and vacant land, individual)", base := .assessedValue, ratioNum := 60, ratioDen := 100, exempt := 36000000, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .household, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m at 60 % is 60 % x NJOP less Rp 36 m" },
   { tax := "PBB-P2 (Jakarta) (residential, company)", base := .assessedValue, ratioNum := 40, ratioDen := 100, exempt := 24000000, conds := [.use [.residential]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .company, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m is 40 % x NJOP less Rp 24 m" },
   { tax := "PBB-P2 (Jakarta) (non-residential and vacant land, company)", base := .assessedValue, ratioNum := 60, ratioDen := 100, exempt := 36000000, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, entity := some .company, statute := "Perda DKI Jakarta 1/2024 art. 33 (4), (6), art. 34 (1): 0.5 % of the NJOP less the NJOPTKP of Rp 60 m, times the share set by Pergub DKI 17/2024 (40 % residential, 60 % non-residential and vacant land); NJOP less Rp 60 m at 60 % is 60 % x NJOP less Rp 36 m" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":2000000001,\"use\":\"residential\"}}") == [3880000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":2000000000,\"use\":\"residential\"}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == [0]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == [0]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":2000000001,\"use\":\"residential\"}}") == [3880000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":2000000000,\"use\":\"residential\"}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end IdGlobal.Y3Property9
