import TaxKernel.Global2

/-!
# MR 5: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. Spec: Ministry CGI March 2023, arts. 364-366 (LFI 2020); JO 1574 bis, LF 2025 Art. 362; MR owner FIXES.md.
2025: Official Ministry CGI, March 2023 (LFI 2020 wording), arts. 364-366; SHA-256 2972be620009381468a05ee21295c8b5b01cdebc15e4a7692c1fcdf861edd71f. LF 2025 Art. 362 changes the scope, not the rates. Initial and rectifying 2024-26 fiscal texts show no later tariff change.
2026: Official Ministry CGI, March 2023 (LFI 2020 wording), arts. 364-366; SHA-256 2972be620009381468a05ee21295c8b5b01cdebc15e4a7692c1fcdf861edd71f. LF 2025 Art. 362 changes the scope, not the rates. Initial and rectifying 2024-26 fiscal texts show no later tariff change.
Parameters:
* timbre de dimension, sheet up to A4, per sheet: {'fixed': 50} (2025) -> {'fixed': 50} (2026); CGI art. 364(1)
* timbre de dimension, sheet up to A3, per sheet: {'fixed': 150} (2025) -> {'fixed': 150} (2026); CGI art. 364(1)
* timbre de dimension, sheet up to A2, per sheet: {'fixed': 200} (2025) -> {'fixed': 200} (2026); CGI art. 364(1)
* bill of lading stamp (maritime), the original handed to the captain: {'fixed': 100} (2025) -> {'fixed': 100} (2026); CGI art. 365(1)
* bill of lading stamp, coastal trade Mauritania to Mauritania: {'fixed': 50} (2025) -> {'fixed': 50} (2026); CGI art. 365(2)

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
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 50, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A4 (21 x 29,7 cm) : 50 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A3"]], base := .none, fixed := 150, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A3 (29,7 x 42 cm) : 150 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A2"]], base := .none, fixed := 200, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A2 (42 x 59,4 cm) : 200 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 100, statute := "CGI art. 365(1): « destiné à être remis au capitaine est soumis à un droit de timbre de 100 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 50, statute := "CGI art. 365(2): « réduit à 50 Ouguiya pour les expéditions par le petit cabotage de port mauritanien à port mauritanien »" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 50, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A4 (21 x 29,7 cm) : 50 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A3"]], base := .none, fixed := 150, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A3 (29,7 x 42 cm) : 150 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A2"]], base := .none, fixed := 200, perSheet := true, statute := "CGI art. 364(1): « feuille de format jusqu’au A2 (42 x 59,4 cm) : 200 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 100, statute := "CGI art. 365(1): « destiné à être remis au capitaine est soumis à un droit de timbre de 100 Ouguiya »" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements maritimes", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 50, statute := "CGI art. 365(2): « réduit à 50 Ouguiya pour les expéditions par le petit cabotage de port mauritanien à port mauritanien »" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [150]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"A3\",\"sheets\":2,\"date\":\"2025-03-01\"}]}") == [300]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"A2\",\"sheets\":1,\"count\":2,\"date\":\"2025-03-01\"}]}") == [400]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [150]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"A3\",\"sheets\":2,\"date\":\"2026-03-01\"}]}") == [300]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"A2\",\"sheets\":1,\"count\":2,\"date\":\"2026-03-01\"}]}") == [400]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end MrGlobal.Z1Records5
