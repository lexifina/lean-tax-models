import TaxKernel.Global2

/-!
# CF 4: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. (B; 2026 unknown): CGI RCA 2017 updated 2023 arts. 187-204 and 321-329.
2025: official CGI RCA 2017 edition updated 2023 by the DGID (finances.gouv.cf; research src cf/rs/cgi2023.txt) arts. 187-204 and 321-329 read. Tariff for 2025 taken from this text (LF 2024 and LF 2025 amendments not read, so). The 2026 finance law was not researched (status stays unknown). The CAR stamp duty has dimension stamps (min 500 F and max 2 000 F), a bill-of-lading stamp and waybill stamps; it has no receipt, cheque or bill stamp in this text; quittances are exempt (chapter V general exemptions: quittances et reçus de toute nature).
2026: official CGI RCA 2017 edition updated 2023 by the DGID (finances.gouv.cf; research src cf/rs/cgi2023.txt) arts. 187-204 and 321-329 read. Tariff for 2025 taken from this text (LF 2024 and LF 2025 amendments not read, so). The 2026 finance law was not researched (status stays unknown). The CAR stamp duty has dimension stamps (min 500 F and max 2 000 F), a bill-of-lading stamp and waybill stamps; it has no receipt, cheque or bill stamp in this text; quittances are exempt (chapter V general exemptions: quittances et reçus de toute nature). The 2026 finance law was not researched: no 2026 charge is computed.
Parameters:
* timbre de dimension, papier registre 42 x 54, per sheet (minimum 500 F, maximum 2 000 F): {'fixed': 2000} (2025) -> None (2026, from 2026-01-01); CGI art. 321
* timbre de dimension, papier normal, per sheet (minimum 500 F, maximum 2 000 F): {'fixed': 1000} (2025) -> None (2026, from 2026-01-01); CGI art. 321
* timbre de dimension, demi-feuille, per sheet (minimum 500 F, maximum 2 000 F): {'fixed': 500} (2025) -> None (2026, from 2026-01-01); CGI art. 321
* stamp on bills of lading, per bill whatever the number of copies: {'fixed': 10000} (2025) -> None (2026, from 2026-01-01); CGI art. 328
* stamp on waybills, domestic carriage of goods: {'fixed': 1000} (2025) -> None (2026, from 2026-01-01); CGI art. 329
* stamp on waybills, international carriage of goods: {'fixed': 2000} (2025) -> None (2026, from 2026-01-01); CGI art. 329
* : None (2025) -> None (2026); CGI RCA (finance law 2026 not read)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace CfGlobal.K4Records4
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (W1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["register"]], base := .none, fixed := 2000, perSheet := true, cap := 2000, statute := "CGI art. 321: papier registre 42 x 54 2000 FCFA par feuille, plafond 2 000 F (\"class\": \"register\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["normal"]], base := .none, fixed := 1000, perSheet := true, cap := 2000, statute := "CGI art. 321: papier normal 1000 FCFA par feuille, plafond 2 000 F (\"class\": \"normal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["half"]], base := .none, fixed := 500, perSheet := true, cap := 2000, statute := "CGI art. 321: demi-feuille 500 FCFA par feuille, plafond 2 000 F (\"class\": \"half\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements et lettres de voiture", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 10000, statute := "CGI art. 328: 10 000 F CFA par connaissement (\"class\": \"billOfLading\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements et lettres de voiture", kinds := ["other"], conds := [.text "class" ["waybill"]], base := .none, fixed := 1000, statute := "CGI art. 329: 1 000 F CFA par lettre de voiture, territoire (\"class\": \"waybill\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements et lettres de voiture", kinds := ["other"], conds := [.text "class" ["waybillInternational"]], base := .none, fixed := 2000, statute := "CGI art. 329: 2 000 F CFA par lettre de voiture internationale (\"class\": \"waybillInternational\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre", kinds := ["contract", "lease", "powerOfAttorney", "other"], unpriced := some "the 2026 stamp tariff of the Central African Republic (finance law 2026) was not read: 2026 not computed", statute := "CGI RCA (finance law 2026 not read)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"register\",\"sheets\":2,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"normal\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"half\",\"sheets\":2,\"count\":2,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2025-03-01\"}]}") == [10000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"waybill\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"waybillInternational\",\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end CfGlobal.K4Records4
