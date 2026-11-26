import TaxKernel.Global2

/-!
# BO 8: recurrent property (4100) (4100), generated (2026-11-23)

Kind `brackets_on_base`, input `property`.
2025: Ley 843 Titulo IV as in the SIN texto ordenado updated to 31.10.2026 (official; every amendment carries an editor note): the last change to these articles is Ley 2493 of 4.8.2003, so the 2025 and 2026 text is the same; art. 63 has the Executive update the band amounts by the official USD/BOB rate, which has stayed at 6.96 since 2011. Deloitte Highlights 2025 and 2026 describe the same municipal tax. IPBI: marginal scale of art. 57 on the avaluo fiscal (art. 54) with fixed amounts 0 / 700 / 1 700 / 3 700 Bs; La Paz applies this scale through its own municipal tax law, and its cadastral discounts (heritage values) are outside the scale. (text A; the municipal adoption from the guides).
2026: Ley 843 Titulo IV as in the SIN texto ordenado updated to 31.10.2026 (official; every amendment carries an editor note): the last change to these articles is Ley 2493 of 4.8.2003, so the 2025 and 2026 text is the same; art. 63 has the Executive update the band amounts by the official USD/BOB rate, which has stayed at 6.96 since 2011. Deloitte Highlights 2025 and 2026 describe the same municipal tax. IPBI: marginal scale of art. 57 on the avaluo fiscal (art. 54) with fixed amounts 0 / 700 / 1 700 / 3 700 Bs; La Paz applies this scale through its own municipal tax law, and its cadastral discounts (heritage values) are outside the scale. (text A; the municipal adoption from the guides).
Parameters:
* IPBI scale on the avaluo fiscal (Bs bands, marginal %; fixed sums 0/700/1 700/3 700): [[200000, '0.35'], [400000, '0.5'], [600000, '1'], [-1, '1.5']] (2025) -> [[200000, '0.35'], [400000, '0.5'], [600000, '1'], [-1, '1.5']] (2026); Ley 843 arts. 54, 56, 57, 63 (texto ordenado 31.10.2026)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BoGlobal.F2Property8
open TaxKernel TaxKernel.Global

def name : String := "4100 recurrent property (4100) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "recurrent property (4100)", base := .assessedValue, rate := { bands := [{ upTo := 200000, rateNum := 7 }, { upTo := 400000, rateNum := 10 }, { upTo := 600000, rateNum := 20 }, { rateNum := 30 }], rateDen := 2000 }, statute := "Ley 843 arts. 54, 56, 57, 63 (texto ordenado 31.10.2026)" }]
def levies26 : List PropertyLevy :=
  [{ tax := "recurrent property (4100)", base := .assessedValue, rate := { bands := [{ upTo := 200000, rateNum := 7 }, { upTo := 400000, rateNum := 10 }, { upTo := 600000, rateNum := 20 }, { rateNum := 30 }], rateDen := 2000 }, statute := "Ley 843 arts. 54, 56, 57, 63 (texto ordenado 31.10.2026)" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000}}") == [9700]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000}}") == [9700]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BoGlobal.F2Property8
