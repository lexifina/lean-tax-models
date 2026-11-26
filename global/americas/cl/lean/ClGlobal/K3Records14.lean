import TaxKernel.Global2

/-!
# CL 14: Impuesto de Timbres y Estampillas (documentos de crédito) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `records`. (PwC WWTS Chile, reviewed 30.10.2026).
2025: PwC WWTS Chile (pages last reviewed 30.10.2026, after Ley 21.850 of 17.10.2026, whose measures do not touch the taxes below in 2026). No transfer taxes in Chilean law; stamp tax (DL 3.475) on documents evidencing money-lending operations: 0.066 % per month or fraction, maximum 0.8 %; 0.332 % for documents payable on demand or without expiry. 2025 incomplete; parameters for both years: real estate transfer none; stamp on loans as above. Stamp NOT BUILDABLE without a loan input (none for real estate transfers).
2026: PwC WWTS Chile (pages last reviewed 30.10.2026, after Ley 21.850 of 17.10.2026, whose measures do not touch the taxes below in 2026). No transfer taxes in Chilean law; stamp tax (DL 3.475) on documents evidencing money-lending operations: 0.066 % per month or fraction, maximum 0.8 %; 0.332 % for documents payable on demand or without expiry. 2025 incomplete; parameters for both years: real estate transfer none; stamp on loans as above. Stamp NOT BUILDABLE without a loan input (none for real estate transfers).
Parameters:
* stamp tax on credit documents, per month or fraction: 0.066 (2025) -> 0.066 (2026); DL 3.475 art. 1 No. 3
* stamp tax on credit documents, maximum: 0.8 (2025) -> 0.8 (2026); DL 3.475 art. 1 No. 3
* stamp tax on credit documents payable on demand or without expiry: 0.332 (2025) -> 0.332 (2026); DL 3.475 art. 1 No. 3

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ClGlobal.K3Records14
open TaxKernel TaxKernel.Global

def name : String := "4400 Impuesto de Timbres y Estampillas (documentos de crédito) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" false false, .atMost "termMonths" 12, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 33 }], rateDen := 50000 }, perMonth := 12, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): 0,066 % a started month (term up to 12 months)" },
   { list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" false false, .above "termMonths" 12, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 1 }], rateDen := 125 }, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): the maximum 0,8 % (a term above 12 months: 13 x 0,066 % exceeds it)" },
   { list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" true false, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 83 }], rateDen := 25000 }, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): 0,332 % on demand or without expiry" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" false false, .atMost "termMonths" 12, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 33 }], rateDen := 50000 }, perMonth := 12, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): 0,066 % a started month (term up to 12 months)" },
   { list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" false false, .above "termMonths" 12, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 1 }], rateDen := 125 }, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): the maximum 0,8 % (a term above 12 months: 13 x 0,066 % exceeds it)" },
   { list := .documents, oecd := .transactions, tax := "Impuesto de Timbres y Estampillas (documentos de crédito)", kinds := ["loan"], conds := [.flagOr "onDemand" true false, .textOr "role" ["issuer"] "issuer"], rate := { bands := [{ rateNum := 83 }], rateDen := 25000 }, statute := "DL 3.475 art. 1 No. 3 (0,066 % por cada mes o fracción, máximo 0,8 %; 0,332 % a la vista o sin vencimiento): 0,332 % on demand or without expiry" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":6,\"date\":\"2025-03-03\"}]}") == [39600]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":36,\"date\":\"2025-03-03\"}]}") == [80000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"onDemand\":true,\"date\":\"2025-03-03\"}]}") == [33200]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":6,\"role\":\"holder\",\"date\":\"2025-03-03\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":6,\"date\":\"2026-03-03\"}]}") == [39600]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":36,\"date\":\"2026-03-03\"}]}") == [80000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"onDemand\":true,\"date\":\"2026-03-03\"}]}") == [33200]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"loan\",\"amount\":10000000,\"termMonths\":6,\"role\":\"holder\",\"date\":\"2026-03-03\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end ClGlobal.K3Records14
