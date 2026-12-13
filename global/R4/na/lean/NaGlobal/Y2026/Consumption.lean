import NaGlobal.Consumption
import NaGlobal.FamilyIds

/-!
# Namibia 2026: excise duties (SACU common excise tariff, Schedule 1 Part 2A) (builder B7, reviewer R6 na 11)

GN 111 of 2026 (Government Gazette 8871 of 23.3.2026, signed 11.3.2026, in operation from 25 February 2026) re-enacts
Schedule 1 Part 2A of the Customs and Excise Act 20 of 1998 (lac.org.na/laws/2026/8871.pdf, text layer; research
`y2026/research/na.json` entry 11): '104.10.20 2203.00.90 R149.98/li aa'; '104.15.03 2204.21.41 R6.15/li';
'2208.30.10 R302.84/li aa'; '2402.20.90 R11.79/10 cigarettes' (the notice prints rand; N$ at par). Compared line by
line with GN 97 of 2025 (from 12.3.2025): every alcohol and tobacco line rises. From 1.1.2026 to 24.2.2026 the
2025/2026 amounts (entries 1, 3, 5, 7 of the 2025 list) continue. The 2025 model holds beer, unfortified wine, whisky
and cigarettes only; the other 2026 lines are not modelled (ledger rows built: false). Duty in whole N$, rounded
down, as the 2025 family (`R4.Exc.toRule`). A day is the model's unit: the whole of 25.2.2026 takes the new amounts.
-/

namespace NaGlobal.Y2026
open TaxKernel TaxKernel.Global

-- L057 D5: the day as a typed value (table bounds); its text below
def from26Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2026 2 25
def from26 : String := from26Day.iso

/-- the 2025/2026 rules (GN 97 of 2025) as they stand on 1.1.2026: entries 1, 3, 5, 7 of the 2025 list -/
def accises25 : List R4.Exc := [1, 3, 5, 7].map fun i => accises.getD i default

def cite26 (what : String) : String :=
  s!"Sch. 1 Part 2A {what} (GN 111 of 2026, Government Gazette 8871 of 23.3.2026, in operation from 25 February 2026)"

/-- the 2026/2027 amounts from 25 February 2026 -/
def amount26 (e : R4.Exc) (num : Int) (what : String) : R4.Exc := { e with perUnitNum := num, statute := cite26 what }

def accises26 : List R4.Exc :=
  [amount26 (accises25.getD 0 default) 149980 "104.10.20 (2203.00.90): N$149.98 per litre of absolute alcohol",
   amount26 (accises25.getD 1 default) 6150 "104.15.03 (2204.21.41): N$6.15 per litre",
   amount26 (accises25.getD 2 default) 302840 "104.23.05 (2208.30.10): N$302.84 per litre of absolute alcohol",
   amount26 (accises25.getD 3 default) 1179 "104.30.07 (2402.20.90): N$11.79 per 10 cigarettes"]

def upTo26 (e : R4.Exc) : ExciseRule :=
  { e.toRule with validFrom := none, validTo := some from26Day, statute := e.statute ++ "; 2026: to 24 February 2026 (GN 111 of 2026 applies from 25 February 2026)" }

def from26Rule (e : R4.Exc) : ExciseRule := { e.toRule with validFrom := some from26Day, validTo := none }

/-- 1.1.2026-24.2.2026: the 2025/2026 amounts; from 25.2.2026: the 2026/2027 amounts -/
def accisesD26 : List ExciseRule := accises25.map upTo26 ++ accises26.map from26Rule

def excise26 : Family := Family.withFamilyId ( exciseRuleFamily "Excise duties (SACU common excise tariff, Schedule 1 Part 2)" accisesD26) NaGlobal.FamilyIds.fam5121ExciseDutiesSacuCommonExciseTarif

def line26 (good : String) (qty abv : Nat) (date : String) : CanonGlobal :=
  excT s!"\{\"id\":\"t\",\"year\":{date.take 4},\"household\":\{\"id\":\"t\",\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":100000,\"quantity\":{qty},\"abvBp\":{abv},\"date\":\"{date}\"}]}"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.name == excise.name
-- beer, 100 l at 5 % = 5 l of absolute alcohol: 24.2.2026 5 x 145.07 = 725.35; 25.2.2026 5 x 149.98 = 749.90;
-- 31.12.2025 through the 2025 family: 725
#guard (excise26.run [] (line26 "beer" 100000 500 "2026-02-24") []).map (·.due) == [725]
#guard (excise26.run [] (line26 "beer" 100000 500 "2026-02-25") []).map (·.due) == [749]
#guard (exciseRuleCharges accisesD (line26 "beer" 100000 500 "2025-12-31")).map (·.due) == [725]
-- unfortified wine, 100 l at 12 %: 595 before 25.2.2026, 615 after
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.run [] (line26 "wine" 100000 1200 "2026-02-24") []).map (·.due) == [595]
#guard (excise26.run [] (line26 "wine" 100000 1200 "2026-12-31") []).map (·.due) == [615]
-- whisky, 10 l at 40 % = 4 l aa: 4 x 292.91 = 1171.64; 4 x 302.84 = 1211.36
#guard (excise26.run [] (line26 "spirits" 10000 4000 "2026-01-01") []).map (·.due) == [1171]
#guard (excise26.run [] (line26 "spirits" 10000 4000 "2026-07-01") []).map (·.due) == [1211]
-- 200 cigarettes: 20 x 11.40 = 228; 20 x 11.79 = 235.80; 31.12.2025 through the 2025 family: 228
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.run [] (line26 "cigarettes" 200000 0 "2026-02-24") []).map (·.due) == [228]
#guard (excise26.run [] (line26 "cigarettes" 200000 0 "2026-02-25") []).map (·.due) == [235]
#guard (exciseRuleCharges accisesD (line26 "cigarettes" 200000 0 "2025-12-31")).map (·.due) == [228]
-- one charge per good and date (the two windows do not overlap)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.run [] (line26 "beer" 100000 500 "2026-03-01") []).length == 1

end NaGlobal.Y2026
