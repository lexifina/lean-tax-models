import TaxKernel.Global2

/-!
# CH 17: Eidgenössische Umsatzabgabe (4400), generated (2026-11-23)

Kind `flat_on_base`, input `records`. StG Art. 13, 16, 17 read in switzerland-law (641.10).
2025: switzerland-law: no StG (SR 641.10) version dated after the one in force on 2025-07-01 (repo current to 2026-10-01; commit subjects read 2024-06..2026-10). Umsatzabgabe Art. 13-16 unchanged. | Eidgenoessische Umsatzabgabe read (StG Art. 13, 16, 17, switzerland-law HEAD; same text in force all of 2025 and 2026): a transfer for consideration of taxable securities where a party or intermediary is a securities dealer bears 1.5 per mille of the consideration for securities issued by a Swiss resident and 3 per mille for foreign ones; the dealer owes half a duty for itself (when a party) and for each party that is neither a registered dealer nor an exempt investor, so an individual buyer or seller bears 0.75 / 1.5 per mille. Input: disposals[].proceeds of shares and bonds (sales); purchases are not an input, and whether a Swiss dealer is involved is assumed (no input).
2026: switzerland-law: no StG (SR 641.10) version dated after the one in force on 2025-07-01 (repo current to 2026-10-01; commit subjects read 2024-06..2026-10). Umsatzabgabe Art. 13-16 unchanged. | Eidgenoessische Umsatzabgabe read (StG Art. 13, 16, 17, switzerland-law HEAD; same text in force all of 2025 and 2026): a transfer for consideration of taxable securities where a party or intermediary is a securities dealer bears 1.5 per mille of the consideration for securities issued by a Swiss resident and 3 per mille for foreign ones; the dealer owes half a duty for itself (when a party) and for each party that is neither a registered dealer nor an exempt investor, so an individual buyer or seller bears 0.75 / 1.5 per mille. Input: disposals[].proceeds of shares and bonds (sales); purchases are not an input, and whether a Swiss dealer is involved is assumed (no input).
Parameters:
* Umsatzabgabe borne by a non-dealer party, Swiss securities (half of 1.5 per mille): 0.075 (2025) -> 0.075 (2026); StG Art. 16 Abs. 1 Bst. a, Art. 17 Abs. 2
* Umsatzabgabe borne by a non-dealer party, foreign securities (half of 3 per mille): 0.15 (2025) -> 0.15 (2026); StG Art. 16 Abs. 1 Bst. b, Art. 17 Abs. 2

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ChGlobal.K3Records17
open TaxKernel TaxKernel.Global

def name : String := "4400 Eidgenössische Umsatzabgabe (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe", conds := [.flag "dealer" true, .flag "domestic" true], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 4000 }, statute := "StG (SR 641.10) Art. 13 Abs. 1, Art. 16 Abs. 1 (1,5 Promille inländische, 3 Promille ausländische Urkunden), Art. 17 Abs. 2 (halbe Abgabe für jede Vertragspartei, die weder Effektenhändler noch befreiter Anleger ist): Swiss securities, half duty 0,75 Promille" },
   { list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe", conds := [.flag "dealer" true, .flag "domestic" false], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 2000 }, statute := "StG (SR 641.10) Art. 13 Abs. 1, Art. 16 Abs. 1 (1,5 Promille inländische, 3 Promille ausländische Urkunden), Art. 17 Abs. 2 (halbe Abgabe für jede Vertragspartei, die weder Effektenhändler noch befreiter Anleger ist): foreign securities, half duty 1,5 Promille" }]
def levies26 : List RecordLevy :=
  [{ list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe", conds := [.flag "dealer" true, .flag "domestic" true], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 4000 }, statute := "StG (SR 641.10) Art. 13 Abs. 1, Art. 16 Abs. 1 (1,5 Promille inländische, 3 Promille ausländische Urkunden), Art. 17 Abs. 2 (halbe Abgabe für jede Vertragspartei, die weder Effektenhändler noch befreiter Anleger ist): Swiss securities, half duty 0,75 Promille" },
   { list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe", conds := [.flag "dealer" true, .flag "domestic" false], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 2000 }, statute := "StG (SR 641.10) Art. 13 Abs. 1, Art. 16 Abs. 1 (1,5 Promille inländische, 3 Promille ausländische Urkunden), Art. 17 Abs. 2 (halbe Abgabe für jede Vertragspartei, die weder Effektenhändler noch befreiter Anleger ist): foreign securities, half duty 1,5 Promille" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":1000000,\"domestic\":true,\"dealer\":true,\"date\":\"2025-06-02\"}]}") == [750]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":2000000,\"domestic\":false,\"dealer\":true,\"date\":\"2025-06-02\"}]}") == [3000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":500000,\"domestic\":true,\"dealer\":false,\"date\":\"2025-06-02\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":1000000,\"domestic\":true,\"dealer\":true,\"date\":\"2026-06-02\"}]}") == [750]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":2000000,\"domestic\":false,\"dealer\":true,\"date\":\"2026-06-02\"}]}") == [3000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[{\"value\":500000,\"domestic\":true,\"dealer\":false,\"date\":\"2026-06-02\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"securitiesTrades\":[]}")).length == 0

end ChGlobal.K3Records17
