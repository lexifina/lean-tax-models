import TaxKernel.Global2

/-!
# MR 5: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. CGI Loi 2019-018 arts. 350-409; LF 2025 art. 362; LF 2026 amends no stamp article.
2025: Loi 2019-018 CGI text (research src mr/rs/cgi2019.txt; amounts in new ouguiya) arts. 350-409 read, plus the LF 2025 (Loi 2025-001, JO 1574 bis) amendment of art. 362 (research src mr/r8/jo). Mauritania has only the dimension stamp (art. 364), the bill-of-lading stamp (arts. 365-366) and document-issue stamps: no stamp on receipts, cheques, bills (art. 363 2: bills and negotiable instruments are outside the dimension stamp) or leases in this text. LF 2025 art. 362 (nouveau): acts registered free of charge leave the dimension stamp and requests to national competitions are added; the per-sheet tariff of art. 364 is unchanged. LF 2026 (Loi 2026-001) amends no stamp article (R8). the 2019 base text was not re-read against LF 2020-2024.
2026: Loi 2019-018 CGI text (research src mr/rs/cgi2019.txt; amounts in new ouguiya) arts. 350-409 read, plus the LF 2025 (Loi 2025-001, JO 1574 bis) amendment of art. 362 (research src mr/r8/jo). Mauritania has only the dimension stamp (art. 364), the bill-of-lading stamp (arts. 365-366) and document-issue stamps: no stamp on receipts, cheques, bills (art. 363 2: bills and negotiable instruments are outside the dimension stamp) or leases in this text. LF 2025 art. 362 (nouveau): acts registered free of charge leave the dimension stamp and requests to national competitions are added; the per-sheet tariff of art. 364 is unchanged. LF 2026 (Loi 2026-001) amends no stamp article (R8). the 2019 base text was not re-read against LF 2020-2024.
Parameters:
* timbre de dimension, sheet up to A4, per sheet: {'fixed': 20} (2025) -> {'fixed': 20} (2026); CGI art. 364
* timbre de dimension, sheet up to A3, per sheet: {'fixed': 50} (2025) -> {'fixed': 50} (2026); CGI art. 364
* timbre de dimension, sheet up to A2, per sheet: {'fixed': 100} (2025) -> {'fixed': 100} (2026); CGI art. 364
* bill of lading stamp (maritime), the original handed to the captain: {'fixed': 40} (2025) -> {'fixed': 40} (2026); CGI art. 365
* bill of lading stamp, coastal trade Mauritania to Mauritania: {'fixed': 20} (2025) -> {'fixed': 20} (2026); CGI art. 365

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MrGlobal.Z1Records5
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 20, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A4, 20 ouguiya (\"class\": \"A4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A3"]], base := .none, fixed := 50, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A3, 50 ouguiya (\"class\": \"A3\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A2"]], base := .none, fixed := 100, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A2, 100 ouguiya (\"class\": \"A2\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 40, statute := "CGI art. 365: 40 ouguiya sur l'original destiné au capitaine (\"class\": \"billOfLading\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 20, statute := "CGI art. 365: 20 ouguiya, cabotage Mauritanie-Mauritanie (\"class\": \"billOfLadingCoastal\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 20, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A4, 20 ouguiya (\"class\": \"A4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A3"]], base := .none, fixed := 50, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A3, 50 ouguiya (\"class\": \"A3\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A2"]], base := .none, fixed := 100, perSheet := true, statute := "CGI art. 364: feuille jusqu'au A2, 100 ouguiya (\"class\": \"A2\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 40, statute := "CGI art. 365: 40 ouguiya sur l'original destiné au capitaine (\"class\": \"billOfLading\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 20, statute := "CGI art. 365: 20 ouguiya, cabotage Mauritanie-Mauritanie (\"class\": \"billOfLadingCoastal\")" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [60]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"A3\",\"sheets\":2,\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"A2\",\"sheets\":1,\"count\":2,\"date\":\"2025-03-01\"}]}") == [200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2025-03-01\"}]}") == [40]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [40]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [60]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"A3\",\"sheets\":2,\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"A2\",\"sheets\":1,\"count\":2,\"date\":\"2026-03-01\"}]}") == [200]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2026-03-01\"}]}") == [40]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [40]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end MrGlobal.Z1Records5
