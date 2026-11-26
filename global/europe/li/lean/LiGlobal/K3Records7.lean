import TaxKernel.Global2

/-!
# LI 7: Eidgenössische Umsatzabgabe (Zollvertrag) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `records`. (R22): SteG versions 2025-2026; Swiss StG Art. 13, 16, 17 (switzerland-law 641.10).
2025: No real-estate transfer tax in either year (R19: SteG Art. 1, land-register fees only). The Swiss federal securities transfer stamp duty (Umsatzabgabe) applies in Liechtenstein under the customs treaty: Swiss StG Art. 13, 16, 17 at switzerland-law HEAD, no version after the one in force on 1.7.2025 (the CH research entry 17): 1.5 per mille of the consideration for domestic securities, 3 per mille for foreign ones, when a securities dealer is a party or intermediary; the dealer owes half a duty for each party that is neither a registered dealer nor an exempt investor, so an individual bears 0.75 / 1.5 per mille. Inputs: disposals[].proceeds of securities (purchases are not an input).
2026: SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). No real-estate transfer tax: SteG Art. 1 has none; PwC 9.6.2026 lists only Swiss stamp duties (issuance, securities transfer) and the real-estate gains tax; land-register fees (GbHr-GebV LR 214.011, version since 1.8.2024) are fees. | No real-estate transfer tax in either year (R19: SteG Art. 1, land-register fees only). The Swiss federal securities transfer stamp duty (Umsatzabgabe) applies in Liechtenstein under the customs treaty: Swiss StG Art. 13, 16, 17 at switzerland-law HEAD, no version after the one in force on 1.7.2025 (the CH research entry 17): 1.5 per mille of the consideration for domestic securities, 3 per mille for foreign ones, when a securities dealer is a party or intermediary; the dealer owes half a duty for each party that is neither a registered dealer nor an exempt investor, so an individual bears 0.75 / 1.5 per mille. Inputs: disposals[].proceeds of securities (purchases are not an input).
Parameters:
* Umsatzabgabe borne by a non-dealer party, Swiss or Liechtenstein securities (half of 1.5 per mille): 0.075 (2025) -> 0.075 (2026); Swiss StG Art. 16 Abs. 1 Bst. a, Art. 17 Abs. 2
* Umsatzabgabe borne by a non-dealer party, foreign securities (half of 3 per mille): 0.15 (2025) -> 0.15 (2026); Swiss StG Art. 16 Abs. 1 Bst. b, Art. 17 Abs. 2

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace LiGlobal.K3Records7
open TaxKernel TaxKernel.Global

def name : String := "4400 Eidgenössische Umsatzabgabe (Zollvertrag) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe (Zollvertrag)", conds := [.flag "dealer" true, .flag "domestic" true], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 4000 }, statute := "Schweizerisches StG (SR 641.10) Art. 13, 16 Abs. 1, 17 Abs. 2, anwendbar nach dem Zollvertrag (LGBl. 1923/24); SteG Art. 1: keine Grundstücksübertragungssteuer: inländische Urkunden, halbe Abgabe 0,75 Promille" },
   { list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe (Zollvertrag)", conds := [.flag "dealer" true, .flag "domestic" false], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 2000 }, statute := "Schweizerisches StG (SR 641.10) Art. 13, 16 Abs. 1, 17 Abs. 2, anwendbar nach dem Zollvertrag (LGBl. 1923/24); SteG Art. 1: keine Grundstücksübertragungssteuer: ausländische Urkunden, halbe Abgabe 1,5 Promille" }]
def levies26 : List RecordLevy :=
  [{ list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe (Zollvertrag)", conds := [.flag "dealer" true, .flag "domestic" true], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 4000 }, statute := "Schweizerisches StG (SR 641.10) Art. 13, 16 Abs. 1, 17 Abs. 2, anwendbar nach dem Zollvertrag (LGBl. 1923/24); SteG Art. 1: keine Grundstücksübertragungssteuer: inländische Urkunden, halbe Abgabe 0,75 Promille" },
   { list := .securitiesTrades, oecd := .transactions, tax := "Eidgenössische Umsatzabgabe (Zollvertrag)", conds := [.flag "dealer" true, .flag "domestic" false], base := .field "value", rate := { bands := [{ rateNum := 3 }], rateDen := 2000 }, statute := "Schweizerisches StG (SR 641.10) Art. 13, 16 Abs. 1, 17 Abs. 2, anwendbar nach dem Zollvertrag (LGBl. 1923/24); SteG Art. 1: keine Grundstücksübertragungssteuer: ausländische Urkunden, halbe Abgabe 1,5 Promille" }]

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

end LiGlobal.K3Records7
