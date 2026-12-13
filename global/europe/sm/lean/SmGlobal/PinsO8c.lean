import SmGlobal.Y2026.Model
import SmGlobal.F2Gifts11
import SmGlobal.Capital
import SmGlobal.Y2026.Social

/-! # SM pins (O8C): exact-value tests of literal sites (expected values from the statute and hand arithmetic).
Unread for 2026: spouseDepLimit26C 818,714 (13 x 629.78, no saved ISS text). Not law: string/sentinel literals
(Social statute strings, CxxConcepts 1000, HouseholdConcepts 10000, Corporate gC, PitLine ad 40); spendingCapC and
lowIncome* are 2025-only. Employee social 3960 / 2960 at wages 40,000 are already pinned in Y2026/PitLine.lean. -/

namespace SmGlobal.PinsO8c
open Lean TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def J (y v : Nat) (r : String) : String := "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":" ++ toString v ++ ",\"relation\":\"" ++ r ++ "\"}]}"
def W (age : Nat) : String := "{\"id\":\"s\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"s\",\"adults\":[{\"age\":" ++ toString age ++ ",\"wages\":40000}]}}"
open SmGlobal.F2Gifts11 in
def D26 (v : Nat) (r : String) : List Int := dues family26 (gl (J 2026 v r))
open SmGlobal.F2Gifts11 in
def D25 (v : Nat) (r : String) : List Int := dues family25 (gl (J 2025 v r))

-- provenance: statute (L84/1981 art.39 tariff 3) nieceNephew, sm_l84-1981_art039_smlaw_f0f66c15.md sha 8b40b5a2: progressive bands to 4,234,560 = 830,368)
#guard D26 4234560 "nieceNephew" == [830368]
-- provenance: statute (L84/1981 art.39 tariff 5) unrelated, sha 8b40b5a2: 4,234,560 -> 1,340,552)
#guard D26 4234560 "unrelated" == [1340552]
-- provenance: statute (L84/1981 art.39 tariffs 3), 5), sha 8b40b5a2: 1,123,450 -> 116,017 and 195,862)
#guard D26 1123450 "nieceNephew" == [116017]
#guard D26 1123450 "unrelated" == [195862]
-- provenance: statute (L84/1981 art.39, sha 8b40b5a2: 2,000,000 -> 280,000 and 465,000)
#guard D26 2000000 "nieceNephew" == [280000]
#guard D26 2000000 "unrelated" == [465000]
-- provenance: statute (L171/2022 art.23, sm_l171-2022_art023_smlaw.md sha cfddcc86: minimum tax 100 at small values)
#guard D26 1000 "nieceNephew" == [100]
#guard D26 900 "unrelated" == [100]
-- provenance: statute (same tariff unchanged 2025: L84/1981 art.39 sha 8b40b5a2)
#guard D25 4234560 "nieceNephew" == [830368]
#guard D25 1123450 "unrelated" == [195862]

-- provenance: statute (IGR 166/2013 Allegato C art. C1 c.3 (2013 text, footnote 93) «importo massimo di €9.000,00», igr_166_2013_coord_connote.txt sha f846cbbd, quote in Params: 2,345,600 cents -> 480,240)
#guard SmTax26.c3Deduction 2345600 == 480240
-- provenance: statute (IGR art.16 c.8 bis table sha f846cbbd «diminuisce proporzionalmente ... fino ad euro 16.720,00»; row «42.500,01 1.900,00 1.900,00 10.000,00 19,00%»: cap 1,900.00)
#guard SmTax26.e3Credit 5000000 65432100 == 190000
-- provenance: statute (same row: 19 % of spending 6,543.21 = 1,243.21 below the 1,900 cap)
#guard SmTax26.e3Credit 5000000 654321 == 124321
-- provenance: statute (same table, low-income band, sha f846cbbd: 12,345.60 taxable -> 393.70)
#guard SmTax26.e3Credit 1234560 0 == 39370

-- provenance: statute (L141/2025 art.16 (IGR art.46 c.5) and art.54 c.6 18 %: «non superiore al 70 per cento del reddito imponibile d'impresa», 18 %: 1,234,567 - min(2,000,000, 864,196) = 370,371; 18 % = 66,666.78 -> 66,666)
#guard SmGlobal.Y2026.Corporate.cit26.citTax { profit := 1234567, turnover := 10000000, lossesForward := 2000000 } == 66666
-- provenance: statute (2025 rule 80 % and 17 %: 1,234,567 - 987,653 = 246,914; 17 % = 41,975.38 -> 41,975)
#guard SmGlobal.Corporate.p9cit.citTax { profit := 1234567, turnover := 10000000, lossesForward := 2000000 } == 41975

-- provenance: statute (IGR art.41 c.1 a) «posseduti da non più di cinque anni», sha f846cbbd: 60 months taxed, 61 not)
#guard SmGlobal.Capital.gains [{ kind := .realEstate, proceeds := 1234567, cost := 234567, heldMonths := 60 }] == 1000000
#guard SmGlobal.Capital.gains [{ kind := .realEstate, proceeds := 1234567, cost := 234567, heldMonths := 61 }] == 0
-- provenance: statute (IGR art.13 c.2 b) 10 % per L141/2025 art.4: 10 % x 1,234,567 = 123,456.7 -> 123,456 (rounded down))
#guard (SmGlobal.Capital.charges 1000 SmGlobal.Capital.statute26 { id := "h", household := { id := "h" }, disposals := [{ kind := .unlistedShares, proceeds := 1234567, cost := 0 }] }).map (·.due) == [123456]

-- provenance: statute (L157/2022 art.21 FONDISS employer 2,50 % only under 65; L191/2011 art.3: 6 charges at 64, 5 at 65)
#guard (SmGlobal.Y2026.Social.householdCharges (gl (W 64))).length == 6
#guard (SmGlobal.Y2026.Social.householdCharges (gl (W 65))).length == 5

end SmGlobal.PinsO8c
