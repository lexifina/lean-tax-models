import TaxKernel.Global2

/-!
# TT 13: Asset levy on commercial banks and insurance companies (6000), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. Spec: Finance Acts 14/2025 ss. 18, 23(1) and 16/2026 s. 23(b)–(c) (official Gazette).
2025: not levied in 2025; Part XVI starts on 1 January 2026
2026: Part XVI is in force. The eligibility and statutory net total asset inputs are not mapped; the annual charge is not computed.
Parameters:
* asset levy rate: None (2025) -> 0.25 % of statutory net total assets (2026, from 2026-01-01); Miscellaneous Taxes Act Chap. 77:01 ss. 74–75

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
  [{ tax := "Asset levy on commercial banks and insurance companies", sectors := ["bank", "insurer"], rate := { bands := [{ rateNum := 25 }], rateDen := 10000 }, validFrom := "2026-01-01", unpriced := some "requires statutory net total assets and status as a section 16 licensed financial institution or section 4 local insurer; generic sector and balance-sheet assets do not establish these facts", statute := "Miscellaneous Taxes Act Chap. 77:01 ss. 74 and 75(1), inserted by Finance Act 14/2025 ss. 18 and 23(1): “0.25 per cent ... on the total assets of each licensed financial institution and each local insurer”; “total assets net of provisions made for loan losses and taxation recoverables owed by the State”." }]

def family26 : Family := { assetsLevyFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := assetsLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\",\"assets\":1000000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\",\"assets\":1000000000}}") == []
#guard (notes26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"bank\",\"assets\":1000000000}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"insurer\",\"assets\":400000000}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"insurer\",\"assets\":400000000}}") == []
#guard (notes26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000,\"sector\":\"insurer\",\"assets\":400000000}}")).length ≥ 1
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
