import TdGlobal.Model
import TdGlobal.Y2026.Model

/-!
# TD: exact-value pins for literals on the 2026 path (O4C, ltm-o4c, 13 Dec 2026)
Law texts: global/R4/td/law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt (LF 2026, sha256 1dff00179e4a6fc1...)
and exchange/law/TD/cgi-otfip-2025.pdf (CGI 2025, sha256 75b798bb621b7a66...).
Expected values are worked by hand from the quoted words; the arithmetic is beside each guard.
-/

namespace TdGlobal.Pins
open TaxKernel TaxKernel.Global Lean

private def gj (s : String) : Option CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => some g | .error _ => none)
  | .error _ => none

private def famRun (m : GlobalModel) (n : String) (s : String) : List Int :=
  match gj s, m.families.find? (·.name == n) with
  | some g, some f => (f.run [] g []).map (·.due)
  | none, _ => [-999]
  | _, none => [-998]

private def tob := "{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"consumption\":[{\"good\":\"cigarettes\",\"hs\":\"24022000\",\"customsProcedure\":\"externalReleaseForConsumption\",\"customsValue\":100000000,\"customsDutyPaid\":23457000,\"containerType\":\"pack\",\"containerCount\":777,\"amount\":200000000,\"date\":\"2026-03-10\"}]}"
private def drk := "{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"sub\":\"sweetenedDrinks\",\"hs\":\"22021000\",\"customsProcedure\":\"externalReleaseForConsumption\",\"customsValue\":100000000,\"customsDutyPaid\":23457000,\"containerType\":\"can\",\"containerCount\":777,\"amount\":200000000,\"date\":\"2026-03-10\"}]}"
private def milk := "{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"consumption\":[{\"good\":\"milk\",\"sub\":\"milk\",\"hs\":\"04021000\",\"customsProcedure\":\"mfnReleaseForConsumption\",\"customsTreatment\":\"mfn\",\"origin\":\"FR\",\"imported\":true,\"customsValue\":123457000,\"amount\":200000000,\"date\":\"2026-03-10\"}]}"
private def igl (n : Nat) := "{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"incomes\":[{\"kind\":\"business\",\"basis\":\"annualDeclaredTurnoverExclTax\",\"activity\":\"retail\",\"amount\":" ++ toString n ++ ",\"sourceCountry\":\"TD\",\"filingStatus\":\"onTime\",\"specialStatus\":false,\"regimeElection\":\"none\",\"year\":2026}]}"
private def rent := "{\"id\":\"t\",\"year\":2026,\"entity\":\"household\",\"household\":{\"adults\":[{}]},\"incomes\":[{\"kind\":\"rent\",\"basis\":\"gross\",\"propertyUse\":\"private\",\"furnished\":false,\"actualExpensesClaimed\":false,\"sourceCountry\":\"TD\",\"propertyType\":\"dwelling\",\"sub\":\"unfurnishedDwelling\",\"collected\":true,\"amount\":1234567,\"year\":2026}]}"
private def tv (hp : List Nat) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, raw := (Lean.Json.parse ("{\"company\": {\"vehicles\": [" ++ ", ".intercalate (hp.map (fun h => "{\"fiscalHp\": " ++ toString h ++ "}")) ++ "]}}")).toOption.getD Lean.Json.null }
private def iglName := "IGL sur le chiffre d’affaires déclaré du commerçant individuel"

-- Excise duties (LF 2026 art. 44, CGI art. 36 nouveau).
-- provenance: statute (LF 2026 art. 44: "2402 Cigares ... cigarettes | 30% 50FCFA/Paquet"; base 100 000 000 + 23 457 000 = 123 457 000 x 30 % = 37 037 100; 777 packs x 50 = 38 850)
#guard famRun TdGlobal.Y2026.model "5121 Droits d’accises — 2202 et 2402" tob == [37037100, 38850]
-- provenance: statute (LF 2026 art. 44: "2202 Eaux gazeuses et minérales, boissons sucrées | 10% 50 FCFA/Bouteille ou cannette importée"; 123 457 000 x 10 % = 12 345 700; 777 x 50 = 38 850)
#guard famRun TdGlobal.Y2026.model "5121 Droits d’accises — 2202 et 2402" drk == [12345700, 38850]
-- Customs duty on milk (LF 2026 art. 64).
-- provenance: statute (LF 2026 art. 64: "lait des positions tarifaires 04 02 10 00 et 04 02 21 00 est porté de 10% à 20%"; 123 457 000 x 20 % = 24 691 400)
#guard famRun TdGlobal.Y2026.model "5123 Droit de douane — lait" milk == [24691400]

-- IGL of the individual retailer (CGI arts. 31-33 I; CGI art. 229 IV as amended by LF 2026 art. 30).
-- provenance: statute (CGI art. 33 I: cat. B "entre 20 millions et inférieurs à 30 millions", "taux de 5%": 29 999 999 x 5 % = 1 499 999.95 -> 1 499 999)
#guard famRun TdGlobal.Y2026.model iglName (igl 29999999) == [1499999]
-- provenance: statute (CGI art. 33 I: cat. A "compris entre 30 millions et inférieurs à 50 millions": 30 000 000 x 5 % = 1 500 000)
#guard famRun TdGlobal.Y2026.model iglName (igl 30000000) == [1500000]
-- provenance: statute (cat. A top: 49 999 999 x 5 % = 2 499 999.95 -> 2 499 999)
#guard famRun TdGlobal.Y2026.model iglName (igl 49999999) == [2499999]
-- provenance: statute (LF 2026 art. 30, CGI 229 IV: IGL for turnover "inférieur à 50 millions"; 50 000 000 is outside -> no IGL charge)
#guard famRun TdGlobal.Y2026.model iglName (igl 50000000) == []
-- provenance: statute (CGI art. 33 I: cat. B starts at 20 millions; 20 000 000 x 5 % = 1 000 000; 19 999 999 is in the lower categories, not liquidated here)
#guard famRun TdGlobal.Y2026.model iglName (igl 20000000) == [1000000]
#guard famRun TdGlobal.Y2026.model iglName (igl 19999999) == []

-- Private rent (CGI art. 14 II).
-- provenance: statute (CGI art. 14 II: "taux de 30 % à titre de frais de gestion": 1 234 567 x 70 % = 864 196.9 -> 864 196)
#guard ((gj rent).map (fun g => (TdGlobal.Y2026.model.route g).rentalIncome)) == some 864196

-- Company passenger-vehicle tax (CGI art. 199 I).
-- provenance: statute (CGI art. 199 I: "au plus égale à 7 Cv 80.000; plus de 7 CV et au plus égale à 11 Cv 120.000; supérieure à 11 Cv 160.000")
#guard (TdGlobal.tvs.run [] (tv [7]) []).map (·.due) == [80000]
#guard (TdGlobal.tvs.run [] (tv [8]) []).map (·.due) == [120000]
#guard (TdGlobal.tvs.run [] (tv [11]) []).map (·.due) == [120000]
#guard (TdGlobal.tvs.run [] (tv [12]) []).map (·.due) == [160000]

end TdGlobal.Pins
