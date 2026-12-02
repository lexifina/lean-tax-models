import TaxKernel.Global2

/-!
# BJ 5: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. CGI 2026 arts. 399-446.
2025: CGI 2026 edition (research src bj/r8/cgi2026.txt) arts. 399-446 read (droit de timbre). Art. 423 (receipt stamp) was last modified by LF 2025 (in force 1.1.2025), so 2025 and 2026 are identical; R8 found no stamp article amended by LF 2026 or LFR 2026. Fixed dimension stamp 1 200 F per sheet whatever the size (art. 410). Bills 1 F per 1 000 F or part (art. 415). Receipt stamp: 100 F per receipt, plus 1 % of the whole cash payment above 100 000 F collected by the payee (art. 423 s. 4). The State's own acts are borne by the citizen (art. 403). Exempt (art. 402): insurance contracts, employment contracts, shares and bonds, micro-credit loans under 2 000 000 F, acts between authorities.
2026: CGI 2026 edition (research src bj/r8/cgi2026.txt) arts. 399-446 read (droit de timbre). Art. 423 (receipt stamp) was last modified by LF 2025 (in force 1.1.2025), so 2025 and 2026 are identical; R8 found no stamp article amended by LF 2026 or LFR 2026. Fixed dimension stamp 1 200 F per sheet whatever the size (art. 410). Bills 1 F per 1 000 F or part (art. 415). Receipt stamp: 100 F per receipt, plus 1 % of the whole cash payment above 100 000 F collected by the payee (art. 423 s. 4). The State's own acts are borne by the citizen (art. 403). Exempt (art. 402): insurance contracts, employment contracts, shares and bonds, micro-credit loans under 2 000 000 F, acts between authorities.
Parameters:
* droit de timbre de dimension, per sheet whatever the paper size: {'fixed': 1200} (2025) -> {'fixed': 1200} (2026); CGI art. 410
* timbre proportionnel on bills of exchange and promissory notes: 0.1 (2025) -> 0.1 (2026); CGI art. 415
* receipt stamp, fixed, per receipt: {'fixed': 100} (2025) -> {'fixed': 100} (2026); CGI art. 423 s. 2 (LF 2025)
* receipt stamp on cash payments above 100 000 F: 1 (2025) -> 1 (2026); CGI art. 423 s. 4 (LF 2025)
* stamp on air transport contracts (goods): {'fixed': 1000} (2025) -> {'fixed': 1000} (2026); CGI art. 429 s. 1
* stamp on maritime bills of lading: {'fixed': 3000} (2025) -> {'fixed': 3000} (2026); CGI art. 429 s. 2
* share-transfer registration duty not computed: None (2025) -> None (2026); CGI 2025/2026 arts. 318, 320, 321, 347(2), 348(4)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BjGlobal.Z1Records5
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], base := .none, fixed := 1200, perSheet := true, statute := "CGI 2026 art. 410: 1 200 F par feuille, quelle que soit la dimension du papier" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 1000 }, statute := "CGI 2026 art. 415: 1 F par 1 000 F ou fraction de 1 000 F (0,1 %)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], base := .none, fixed := 100, statute := "CGI 2026 art. 423: 100 F par quittance" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance sur les paiements en espèces", kinds := ["receipt"], conds := [.text "paymentMethod" ["cash"], .textOr "role" ["issuer"] "issuer"], above := 100000, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI 2026 art. 423: 1 % du montant total du paiement en espèces supérieur à 100 000 F, perçu par le bénéficiaire" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats de transport et connaissements", kinds := ["other"], conds := [.text "class" ["airWaybill"]], base := .none, fixed := 1000, statute := "CGI 2026 art. 429: contrat de transport de marchandises par air, 1 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats de transport et connaissements", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 3000, statute := "CGI 2026 art. 429: connaissement maritime, 3 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit enregistrement cession actions ou parts sociales", kinds := ["shareTransfer"], base := .none, fixed := 10000, statute := "CGI 2025/2026 art. 348 4): droit fixe de 10 000 F sur les actes portant cession d'actions ou de parts sociales (exceptions of art. 347 not read)" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], base := .none, fixed := 1200, perSheet := true, statute := "CGI 2026 art. 410: 1 200 F par feuille, quelle que soit la dimension du papier" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 1000 }, statute := "CGI 2026 art. 415: 1 F par 1 000 F ou fraction de 1 000 F (0,1 %)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], base := .none, fixed := 100, statute := "CGI 2026 art. 423: 100 F par quittance" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance sur les paiements en espèces", kinds := ["receipt"], conds := [.text "paymentMethod" ["cash"], .textOr "role" ["issuer"] "issuer"], above := 100000, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI 2026 art. 423: 1 % du montant total du paiement en espèces supérieur à 100 000 F, perçu par le bénéficiaire" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats de transport et connaissements", kinds := ["other"], conds := [.text "class" ["airWaybill"]], base := .none, fixed := 1000, statute := "CGI 2026 art. 429: contrat de transport de marchandises par air, 1 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les contrats de transport et connaissements", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 3000, statute := "CGI 2026 art. 429: connaissement maritime, 3 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit enregistrement cession actions ou parts sociales", kinds := ["shareTransfer"], base := .none, fixed := 10000, statute := "CGI 2025/2026 art. 348 4): droit fixe de 10 000 F sur les actes portant cession d'actions ou de parts sociales (exceptions of art. 347 not read)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [3600]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"sheets\":1,\"count\":2,\"date\":\"2025-03-01\"}]}") == [2400]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":5000000,\"date\":\"2025-03-01\"}]}") == [5000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":50000,\"count\":3,\"date\":\"2025-03-01\"}]}") == [300]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [100, 2500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":100000,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"transfer\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"role\":\"holder\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"airWaybill\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2025-03-01\"}]}") == [3000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [3600]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"sheets\":1,\"count\":2,\"date\":\"2026-03-01\"}]}") == [2400]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":5000000,\"date\":\"2026-03-01\"}]}") == [5000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":50000,\"count\":3,\"date\":\"2026-03-01\"}]}") == [300]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"date\":\"2026-03-01\"}]}") == [100, 2500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":100000,\"paymentMethod\":\"cash\",\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"transfer\",\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"role\":\"holder\",\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"airWaybill\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [2000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2026-03-01\"}]}") == [3000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end BjGlobal.Z1Records5
