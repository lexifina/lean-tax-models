import TaxKernel.Global2

/-!
# GN 0: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. CGI art. 599 and DGI Précis fiscal 2026 s. 5.5.2.
2025: Guinea CGI draft text published by the Budget ministry (research src gn/rs/cgi.txt) art. 599 tariff read and matched to the DGI Precis fiscal 2026 (gn/r8, version 10.4.2026) s. 5.5.2, which states the same art. 599 tariff as amended by LF 2025 art. 16 and completed by arrete 99/5330/MEF. Public contracts and business-to-business contracts: marginal bands 1 / 0.5 / 0.25 / 0.10 % of the contract value excluding VAT; bills 1 % of the value; stamped paper 2 000 GNF per sheet (CGI draft); advertising posters. Other acts are listed by arrete. Public-contract and bill stamps are paid by visa for stamp (art. 600 ter III); other acts by mobile stamps. No stamp on cheques or receipts is stated. Unchanged in 2026 (R8).
2026: Guinea CGI draft text published by the Budget ministry (research src gn/rs/cgi.txt) art. 599 tariff read and matched to the DGI Precis fiscal 2026 (gn/r8, version 10.4.2026) s. 5.5.2, which states the same art. 599 tariff as amended by LF 2025 art. 16 and completed by arrete 99/5330/MEF. Public contracts and business-to-business contracts: marginal bands 1 / 0.5 / 0.25 / 0.10 % of the contract value excluding VAT; bills 1 % of the value; stamped paper 2 000 GNF per sheet (CGI draft); advertising posters. Other acts are listed by arrete. Public-contract and bill stamps are paid by visa for stamp (art. 600 ter III); other acts by mobile stamps. No stamp on cheques or receipts is stated. Unchanged in 2026 (R8).
Parameters:
* stamp on public contracts and enterprise-to-enterprise contracts (marginal bands of the contract value): [[10000000, '1'], [100000000, '0.5'], [1000000000, '0.25'], [-1, '0.10']] (2025) -> [[10000000, '1'], [100000000, '0.5'], [1000000000, '0.25'], [-1, '0.10']] (2026); CGI art. 599 I (LF 2025 art. 16)
* stamp on bills of exchange and commercial paper (ordinary and domiciled): 1 (2025) -> 1 (2026); CGI art. 599 I
* stamped paper, per sheet (two pages): {'fixed': 2000} (2025) -> {'fixed': 2000} (2026); CGI art. 599 I
* advertising posters on free paper: {'fixed': 10000} (2025) -> {'fixed': 10000} (2026); CGI art. 599 I
* advertising posters on panels: {'fixed': 100000} (2025) -> {'fixed': 100000} (2026); CGI art. 599 I

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GnGlobal.Z1Records0
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats", kinds := ["contract"], conds := [.text "counterparty" ["state", "company"]], rate := { bands := [{ upTo := 10000000, rateNum := 20 }, { upTo := 100000000, rateNum := 10 }, { upTo := 1000000000, rateNum := 5 }, { rateNum := 2 }], rateDen := 2000 }, statute := "CGI art. 599 I: marché public ou contrat entre entreprises, valeur HT: 1 % jusqu'à 10 millions GNF, 0,5 % de 10 à 100 millions, 0,25 % de 100 millions à 1 milliard, 0,10 % au-delà" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI art. 599 I: effets de commerce, ordinaires et domiciliés, 1 % de la valeur" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre (papier timbré)", kinds := ["other"], conds := [.text "class" ["stampedPaper"]], base := .none, fixed := 2000, perSheet := true, statute := "CGI art. 599 I: papier timbré, la feuille 2 000 GNF (\"class\": \"stampedPaper\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les affiches publicitaires", kinds := ["other"], conds := [.text "class" ["poster"]], base := .none, fixed := 10000, statute := "CGI art. 599 I: affiches publicitaires sur papier libre 10 000 GNF (\"class\": \"poster\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les affiches publicitaires", kinds := ["other"], conds := [.text "class" ["posterPanel"]], base := .none, fixed := 100000, statute := "CGI art. 599 I: affiches sur panneaux de toute dimension, éclairés compris, 100 000 GNF (\"class\": \"posterPanel\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats", kinds := ["contract"], conds := [.text "counterparty" ["state", "company"]], rate := { bands := [{ upTo := 10000000, rateNum := 20 }, { upTo := 100000000, rateNum := 10 }, { upTo := 1000000000, rateNum := 5 }, { rateNum := 2 }], rateDen := 2000 }, statute := "CGI art. 599 I: marché public ou contrat entre entreprises, valeur HT: 1 % jusqu'à 10 millions GNF, 0,5 % de 10 à 100 millions, 0,25 % de 100 millions à 1 milliard, 0,10 % au-delà" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI art. 599 I: effets de commerce, ordinaires et domiciliés, 1 % de la valeur" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre (papier timbré)", kinds := ["other"], conds := [.text "class" ["stampedPaper"]], base := .none, fixed := 2000, perSheet := true, statute := "CGI art. 599 I: papier timbré, la feuille 2 000 GNF (\"class\": \"stampedPaper\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les affiches publicitaires", kinds := ["other"], conds := [.text "class" ["poster"]], base := .none, fixed := 10000, statute := "CGI art. 599 I: affiches publicitaires sur papier libre 10 000 GNF (\"class\": \"poster\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les affiches publicitaires", kinds := ["other"], conds := [.text "class" ["posterPanel"]], base := .none, fixed := 100000, statute := "CGI art. 599 I: affiches sur panneaux de toute dimension, éclairés compris, 100 000 GNF (\"class\": \"posterPanel\")" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":250000000,\"counterparty\":\"company\",\"date\":\"2025-03-01\"}]}") == [925000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":8000000,\"counterparty\":\"state\",\"date\":\"2025-03-01\"}]}") == [80000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":8000000,\"counterparty\":\"individual\",\"date\":\"2025-03-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":4000000,\"date\":\"2025-03-01\"}]}") == [40000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"stampedPaper\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [6000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"poster\",\"count\":4,\"date\":\"2025-03-01\"}]}") == [40000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"posterPanel\",\"date\":\"2025-03-01\"}]}") == [100000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":250000000,\"counterparty\":\"company\",\"date\":\"2026-03-01\"}]}") == [925000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":8000000,\"counterparty\":\"state\",\"date\":\"2026-03-01\"}]}") == [80000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"amount\":8000000,\"counterparty\":\"individual\",\"date\":\"2026-03-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":4000000,\"date\":\"2026-03-01\"}]}") == [40000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"stampedPaper\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [6000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"poster\",\"count\":4,\"date\":\"2026-03-01\"}]}") == [40000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"posterPanel\",\"date\":\"2026-03-01\"}]}") == [100000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end GnGlobal.Z1Records0
