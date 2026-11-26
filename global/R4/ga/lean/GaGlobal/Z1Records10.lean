import TaxKernel.Global2

/-!
# GA 10: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. CGI annotated to LF 2025, arts. 698-801.
2025: Gabon CGI (Loi 027/2008) copy annotated to LF 2025 (research src ga/rs/cgi2025.txt; not an official host). R8 read LF 2026, LFR 2026 and the JO index: no stamp article amended in 2026. Arts. 698-801 read. LF 2025 set the dimension stamp at 500 F per page (art. 722, tagged L.F.2025), abrogated arts. 726-727 and allowed electronic stamps (art. 699). The text has no stamp on receipts (art. 788: quittances et reçus de toute nature are exempt), none on cheques and transfer orders (art. 757), and no proportional stamp on bills. Signatories of bilateral acts, and lenders and borrowers, are jointly liable (art. 700); the State's acts are borne by the other party (art. 701). because the source is an unofficial copy of the consolidated code.
2026: Gabon CGI (Loi 027/2008) copy annotated to LF 2025 (research src ga/rs/cgi2025.txt; not an official host). R8 read LF 2026, LFR 2026 and the JO index: no stamp article amended in 2026. Arts. 698-801 read. LF 2025 set the dimension stamp at 500 F per page (art. 722, tagged L.F.2025), abrogated arts. 726-727 and allowed electronic stamps (art. 699). The text has no stamp on receipts (art. 788: quittances et reçus de toute nature are exempt), none on cheques and transfer orders (art. 757), and no proportional stamp on bills. Signatories of bilateral acts, and lenders and borrowers, are jointly liable (art. 700); the State's acts are borne by the other party (art. 701). because the source is an unofficial copy of the consolidated code.
Parameters:
* timbre de dimension per page (LF 2025): {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 722 (L.F.2025)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GaGlobal.Z1Records10
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], base := .none, fixed := 500, perSheet := true, statute := "CGI art. 722 (LF 2025): le tarif du timbre de dimension est fixé à 500 FCFA par page" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], base := .none, fixed := 500, perSheet := true, statute := "CGI art. 722 (LF 2025): le tarif du timbre de dimension est fixé à 500 FCFA par page" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"sheets\":4,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"sheets\":1,\"count\":3,\"date\":\"2025-03-01\"}]}") == [1500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"sheets\":4,\"date\":\"2026-03-01\"}]}") == [2000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"sheets\":1,\"count\":3,\"date\":\"2026-03-01\"}]}") == [1500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end GaGlobal.Z1Records10
