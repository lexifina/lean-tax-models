import TaxKernel.Global2

/-!
# KM 5: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. official CGI 2023 arts. 368-400; LF 2026 (Loi 25-020/AU) amends no stamp rate.
2025: official CGI 2023 edition of the Union of the Comoros (justice.gouv.km, posted 3.2025; research src km/rs/cgi2023.txt) arts. 368-400 read. R8 read the LF 2026 (Loi 25-020/AU) in full: no stamp rate amended; an LFR 2025 was not posted. Dimension stamp by paper size (art. 381) halved when a one-page act is written on one face of a multi-page paper; proportional 1 % on bills, notes and warrants (art. 392; domiciled bills 1 %, art. 395); stamps of 400, 500, 1 000 KMF in the unique mobile series (art. 370). The text has no stamp on receipts or cheques. Joint liability of signatories (art. 372); State acts: the citizen bears (art. 373).
2026: official CGI 2023 edition of the Union of the Comoros (justice.gouv.km, posted 3.2025; research src km/rs/cgi2023.txt) arts. 368-400 read. R8 read the LF 2026 (Loi 25-020/AU) in full: no stamp rate amended; an LFR 2025 was not posted. Dimension stamp by paper size (art. 381) halved when a one-page act is written on one face of a multi-page paper; proportional 1 % on bills, notes and warrants (art. 392; domiciled bills 1 %, art. 395); stamps of 400, 500, 1 000 KMF in the unique mobile series (art. 370). The text has no stamp on receipts or cheques. Joint liability of signatories (art. 372); State acts: the citizen bears (art. 373).
Parameters:
* timbre de dimension, papier registre (0,42 x 0,54), per sheet: {'fixed': 1500} (2025) -> {'fixed': 1500} (2026); CGI art. 381
* timbre de dimension, papier normal (0,29 x 0,42), per sheet: {'fixed': 1000} (2025) -> {'fixed': 1000} (2026); CGI art. 381
* timbre de dimension, demi-feuille (0,29 x 0,21), per sheet: {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 381
* timbre proportionnel on bills of exchange, notes, warrants (ordinary and domiciled): 1 (2025) -> 1 (2026); CGI arts. 392, 395

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace KmGlobal.Z1Records5
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["register"]], base := .none, fixed := 1500, perSheet := true, statute := "CGI 2023 art. 381: papier registre 1 500 KMF par feuille (\"class\": \"register\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["normal"]], base := .none, fixed := 1000, perSheet := true, statute := "CGI 2023 art. 381: papier normal 1 000 KMF par feuille (\"class\": \"normal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["half"]], base := .none, fixed := 500, perSheet := true, statute := "CGI 2023 art. 381: demi-feuille 500 KMF (\"class\": \"half\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI 2023 art. 392: 1 % du montant des lettres de change, billets à ordre ou au porteur et warrants (art. 395: effets domiciliés 1 %)" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["register"]], base := .none, fixed := 1500, perSheet := true, statute := "CGI 2023 art. 381: papier registre 1 500 KMF par feuille (\"class\": \"register\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["normal"]], base := .none, fixed := 1000, perSheet := true, statute := "CGI 2023 art. 381: papier normal 1 000 KMF par feuille (\"class\": \"normal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["half"]], base := .none, fixed := 500, perSheet := true, statute := "CGI 2023 art. 381: demi-feuille 500 KMF (\"class\": \"half\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "CGI 2023 art. 392: 1 % du montant des lettres de change, billets à ordre ou au porteur et warrants (art. 395: effets domiciliés 1 %)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"register\",\"sheets\":2,\"date\":\"2025-03-01\"}]}") == [3000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"normal\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [3000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"half\",\"sheets\":1,\"count\":2,\"date\":\"2025-03-01\"}]}") == [1000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":3000000,\"date\":\"2025-03-01\"}]}") == [30000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"register\",\"sheets\":2,\"date\":\"2026-03-01\"}]}") == [3000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"normal\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [3000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"half\",\"sheets\":1,\"count\":2,\"date\":\"2026-03-01\"}]}") == [1000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":3000000,\"date\":\"2026-03-01\"}]}") == [30000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end KmGlobal.Z1Records5
