import TaxKernel.Global2

/-!
# BR 12: IOF-Seguros (5120), generated (2026-11-23)

Kind `table_by_class`, input `records`. (propagation): RIOF art. 22, Câmara dos Deputados norma atualizada fetched 22.11.2026.
2025: entry 12: RIOF art. 22 § 1º II-IV (Decretos 6.339/2008, 12.132/2024): 7,38 % other insurance, 2,38 % private health, 0,38 % life, personal and work accidents (A)
2026: RIOF art. 22 with its amendment notes (Câmara norma atualizada, 22.11.2026): no 2026 decree touches the 7,38 / 2,38 / 0,38 % rates; VGBL: 5 % above R$ 600 000 a year from 1.1.2026 (Decreto 12.499/2025), listed
Parameters:
* rate_other_insurance: 7.38 (2025) -> 7.38 (2026); RIOF art. 22 § 1º IV (Decreto 6.339/2008)
* rate_private_health: 2.38 (2025) -> 2.38 (2026); RIOF art. 22 § 1º III
* rate_life_accident_work: 0.38 (2025) -> 0.38 (2026); RIOF art. 22 § 1º II (Decreto 12.132/2024)
* : None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BrGlobal.K3Records12
open TaxKernel TaxKernel.Global

def name : String := "5120 IOF-Seguros (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["other"]], rate := { bands := [{ rateNum := 369 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º IV: demais operações de seguro 7,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["health"]], rate := { bands := [{ rateNum := 119 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º III: seguros privados de assistência à saúde 2,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["life"]], rate := { bands := [{ rateNum := 19 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º II: seguros de vida e congêneres, de acidentes pessoais e do trabalho 0,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["vgbl"]], unpriced := some "IOF on VGBL contributions needs the year's contributions to all insurers and, for 2025, the dates of effect after DL 176/2025 and ADC 96 (not read)", statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º I i), V (Decretos 12.466 and 12.499/2025)" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["other"]], rate := { bands := [{ rateNum := 369 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º IV: demais operações de seguro 7,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["health"]], rate := { bands := [{ rateNum := 119 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º III: seguros privados de assistência à saúde 2,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["life"]], rate := { bands := [{ rateNum := 19 }], rateDen := 5000 }, statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º II: seguros de vida e congêneres, de acidentes pessoais e do trabalho 0,38 %" },
   { list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"], conds := [.text "class" ["vgbl"]], unpriced := some "IOF on VGBL contributions needs the year's contributions to all insurers and, for 2025, the dates of effect after DL 176/2025 and ADC 96 (not read)", statute := "Decreto 6.306/2007 (RIOF) art. 22 § 1º I i), V (Decretos 12.466 and 12.499/2025)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"other\",\"amount\":10000,\"date\":\"2025-02-01\"}]}") == [738]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"health\",\"amount\":10000,\"date\":\"2025-02-01\"}]}") == [238]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"life\",\"amount\":10000,\"date\":\"2025-02-01\"}]}") == [38]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"other\",\"amount\":10000,\"date\":\"2026-02-01\"}]}") == [738]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"health\",\"amount\":10000,\"date\":\"2026-02-01\"}]}") == [238]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"life\",\"amount\":10000,\"date\":\"2026-02-01\"}]}") == [38]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end BrGlobal.K3Records12
