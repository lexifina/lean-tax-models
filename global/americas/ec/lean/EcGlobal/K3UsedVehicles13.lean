import TaxKernel.Global2

/-!
# EC 13: Impuesto a la compra de vehiculos usados (1 %) (5200), generated (2026-11-23)

Kind `flat_on_base`, input `records`. SRI Impuestos vehiculares page, read 23.11.2026.
2025: SRI official page (read 23.11.2026): the 1 % tax on purchases of used vehicles on the contract value, not below the SRI appraisal (FONDVIAL law, R.O. 335 of 1998), the same in 2025 and 2026
2026: unchanged in 2026: the same SRI page and law
Parameters:
* tax on purchase of used vehicles: 1 (2025) -> 1 (2026); Ley Sustitutiva Ley Fondo de Vialidad de Loja (FONDVIAL) R.O. 335 of 9.6.1998

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace EcGlobal.K3UsedVehicles13
open TaxKernel TaxKernel.Global

def name : String := "5200 Impuesto a la compra de vehiculos usados (1 %) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .purchases, oecd := .useOfGoods, tax := "Impuesto a la compra de vehiculos usados (1 %)", kinds := ["vehicle"], conds := [.flag "used" true], base := .maxOf ["price", "assessed"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Ley Sustitutiva de la Ley del Fondo de Vialidad de Loja (FONDVIAL), R.O. 335 de 9.6.1998: 1 % del valor del contrato de compraventa, no inferior al avalúo del SRI (SRI, Impuestos vehiculares)" }]
def levies26 : List RecordLevy :=
  [{ list := .purchases, oecd := .useOfGoods, tax := "Impuesto a la compra de vehiculos usados (1 %)", kinds := ["vehicle"], conds := [.flag "used" true], base := .maxOf ["price", "assessed"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Ley Sustitutiva de la Ley del Fondo de Vialidad de Loja (FONDVIAL), R.O. 335 de 9.6.1998: 1 % del valor del contrato de compraventa, no inferior al avalúo del SRI (SRI, Impuestos vehiculares)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":true,\"price\":8000,\"assessed\":10000,\"date\":\"2025-04-10\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":true,\"price\":12000,\"assessed\":10000,\"date\":\"2025-04-10\"}]}") == [120]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":false,\"price\":30000,\"assessed\":30000,\"date\":\"2025-04-10\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":true,\"price\":8000,\"assessed\":10000,\"date\":\"2026-04-10\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":true,\"price\":12000,\"assessed\":10000,\"date\":\"2026-04-10\"}]}") == [120]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[{\"kind\":\"vehicle\",\"used\":false,\"price\":30000,\"assessed\":30000,\"date\":\"2026-04-10\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"purchases\":[]}")).length == 0

end EcGlobal.K3UsedVehicles13
