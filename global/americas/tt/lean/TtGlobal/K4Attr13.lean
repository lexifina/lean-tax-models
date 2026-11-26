import TaxKernel.Global2

/-!
# TT 13: Asset levy on commercial banks and insurance companies (6000), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. budget statement 2025-26 (B).
2025: not levied in 2025 (the asset levy starts on 1.1.2026)
2026: New levy from 1.1.2026 per the budget statement (B).
Parameters:
* asset levy rate: None (2025) -> 0.25 % of assets (commercial banks and insurance companies) (2026, from 2026-01-01); Finance Act 2025 (budget statement 2025-26)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TtGlobal.K4Attr13
open TaxKernel TaxKernel.Global

def name : String := "6000 Asset levy on commercial banks and insurance companies (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def family25 : Family := { name := name, covers := [], run := fun _ _ _ => [] }
def notes25 (_ : CanonGlobal) : List String := []

def levies26 : List AssetsLevy :=
  [{ tax := "Asset levy on commercial banks and insurance companies", sectors := ["bank", "insurer"], rate := { bands := [{ rateNum := 25 }], rateDen := 10000 }, validFrom := "2026-01-01", statute := "Finance Act 2025 (budget statement 2025-26; the Act not read): 0.25 % of the assets of commercial banks and insurance companies from 1.1.2026; entities in special economic zones excluded (not an input: a company is taken as outside a zone)" }]

def family26 : Family := { assetsLevyFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := assetsLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\",\"assets\":1000000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\",\"assets\":1000000000}}") == [2500000]
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"insurer\",\"assets\":400000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"insurer\",\"assets\":400000000}}") == [1000000]
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"general\",\"assets\":400000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"general\",\"assets\":400000000}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"assets\":400000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"assets\":400000000}}") == []
#guard (notes26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"assets\":400000000}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\"}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\"}}") == []
#guard (notes26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end TtGlobal.K4Attr13
