import R4Common
import TaxKernel.Global2

/-! # CD 2025: Social (P3-P7; generated from specs/pkgs/cd.json)

CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %) (Décret n° 18/041 du 24 novembre 2018 fixant les taux de cotisations dues à la CNSS art. 2-4, 8, 10 (droitcongolais.info file 830.11.18.8); assiette déplafonnée (Ordonnance 92-087 du 20 août 1992; arrêté du 1er mars 2013) [text version: Décret n° 18/041 du 24 novembre 2018 as published (droitcongolais.info file 830.11.18.8); no later rate decree located (flag)]): art. 2: prestations aux familles '6,5 %, à charge exclusive de l'employeur'; art. 3: pensions 10 %: '5 % à charge de l'employeur; 5 % à charge du travailleur'; art. 4: risques professionnels '1,5 % à charge exclusive de l'employeur'; art. 8: base not below the SMIG; art. 10: transitional rates only to 1 January 2019.

ONEM: Arrêté 095/2018 art. 1 sets «0,2% de la rémunération mensuelle payée» before the signature of Arrêté 028/2025 (25 September 2025). The latter's art. 1 sets «0,5 %», art. 6 covers unpaid contributions and art. 10 commences on signature. Date supplied: rate for that remuneration event; no date: uniform calendar-day allocation of annual remuneration (calculation convention, actual timing unknown). 2026 retains 0.5%. See for official URLs, hashes, versions and conditions.

INPP contribution (employer, vocational training: 3 % / 2 % / 1 % of pay by headcount) (Ordonnance-loi 206 of 29 June 1964 and Decree 09/55 of 3 December 2009 (INPP); interministerial rate order after 1984 not read; rates by headcount from PwC Worldwide Tax Summaries, Congo, Democratic Republic of the, Individual - Other taxes, social security section: last reviewed 15 October 2024 (copy of 2025-11-14) and the same rates on the page last reviewed 21 April 2026): Secondary-source sweep (2026-11-22): the guide gives an employer-only INPP contribution of 3 % for private employers with at most 50 employees and for State-owned companies, 2 % for 51-300 employees and 1 % above 300; the same three rates appear in the PwC review of 15 October 2024 (captured November 2025) and of 21 April 2026, so they held through 2025. Kernel 2.6.0 employer facts: the employer's headcount ('employerEmployees' of an adult, 'employees' of a company); headcount unknown -> no charge, incomplete (never guessed). Worked cases (hand): wages 1 000 000 at an employer of 40 -> 30 000; of 120 -> 20 000; of 400 -> 10 000; no headcount -> nothing, listed; company payroll 10 000 000 with 40 employees -> 300 000, with 301 -> 100 000. -/

namespace CdGlobal
open TaxKernel TaxKernel.Global

def cnss : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %)" 1300 (-1) "Décret n° 18/041 du 24 novembre 2018 fixant les taux de cotisations dues à la CNSS art. 2-4, 8, 10 (droitcongolais.info file 830.11.18.8); assiette déplafonnée (Ordonnance 92-087 du 20 août 1992; arrêté du 1er mars 2013) [text version: Décret n° 18/041 du 24 novembre 2018 as published (droitcongolais.info file 830.11.18.8); no later rate decree located (flag)]" (level := .social)

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((cnss.run [] cnssT []).map (·.due)) == [130000]

/-- National DRC: Arrêté 095/2018 art. 1: «0,2% de la rémunération mensuelle
payée»; Arrêté 028/2025 art. 1: «0,5 % de la rémunération mensuelle payée».
Art. 10: «entre en vigueur à la date de sa signature», stamped 25 September 2025.
Art. 6: «Les contributions non acquittées à la date d'entrée en vigueur» use the
new rate. Both official copies and hashes: owners/CD/ONEM_Q57_SOURCE.md.
Undated annual remuneration is spread uniformly over calendar days; this is a
calculation convention, not a statutory presumption about actual payment dates. -/
def onemDue (g : CanonGlobal) (amount : Int) : Int :=
  let base := pos amount
  if g.year != 2025 then divR .down (50 * base) BP else
  if (g.raw.getObjVal? "onemUnpaidAtCommencement").toOption == some (.bool true) then
    divR .down (50 * base) BP
  else
    let start := (dayOfYear? 2025 "2025-09-25").getD 267
    match dayOfYear? 2025 (strField g.raw "date") with
    | some d => divR .down ((if d < start then 20 else 50) * base) BP
    | none =>
      let n : Int := Int.ofNat (daysInYear 2025)
      let before : Int := Int.ofNat start
      divR .down ((20 * before + 50 * (n - before)) * base) (BP * n)

def onemStatute : String :=
  "Arrêté 095/CAB/MINETAT/MTEPS/01/2018 art. 1: 0.2% of monthly remuneration paid; Arrêté 028/CAB/MIN.ET/FMW/RK/09/2025 arts. 1, 6, 10: 0.5% from signature stamped 25 September 2025, including contributions unpaid at commencement. National DRC; official copies and hashes: owners/CD/ONEM_Q57_SOURCE.md."

def onem : Family :=
  let f := R4.payrollFamily .payroll "Contribution patronale à l'ONEM (0,5 %)" 50 onemStatute (level := .central)
  { f with run := fun args g prior => (f.run args g prior).map fun ch =>
      { ch with due := onemDue g ch.base, statute := ch.statute ++ (if g.year == 2025 && (dayOfYear? 2025 (strField g.raw "date")).isNone && !((g.raw.getObjVal? "onemUnpaidAtCommencement").toOption == some (.bool true)) then "; undated annual pay uniformly allocated by calendar days; actual monthly payment and settlement facts not established" else "") } }

def onemT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((onem.run [] onemT []).map (·.due)) == [2805]
#guard onemDue { onemT with raw := Lean.Json.mkObj [("date", .str "2025-09-24")] } 1000000 == 2000
#guard onemDue { onemT with raw := Lean.Json.mkObj [("date", .str "2025-09-25")] } 1000000 == 5000
#guard onemDue { onemT with raw := Lean.Json.mkObj [("onemUnpaidAtCommencement", .bool true)] } 1000000 == 5000
#guard onemDue { onemT with year := 2026, raw := Lean.Json.mkObj [("date", .str "2026-09-24")] } 1000000 == 5000
#guard onemDue { onemT with year := 2026, raw := Lean.Json.mkObj [("date", .str "2026-09-25")] } 1000000 == 5000


def inppLevy : EmployerLevy := { name := "INPP contribution (employer, 3 % / 2 % / 1 % by headcount)", level := .central, companies := true, rules := [{ rateBp := 300, tests := [.employeesAtMost 50], ifUnknown := .gradeC, statute := "Ordonnance-loi 206 of 29 June 1964 and Decree 09/55 of 3 December 2009 (INPP); interministerial rate order after 1984 not read; rates by headcount from PwC Worldwide Tax Summaries, Congo, Democratic Republic of the, Individual - Other taxes, social security section: last reviewed 15 October 2024 (copy of 2025-11-14) and the same rates on the page last reviewed 21 April 2026; up to 50 employees (and State-owned companies): 3 %" }, { rateBp := 200, tests := [.employeesAtLeast 51, .employeesAtMost 300], ifUnknown := .gradeC, statute := "Ordonnance-loi 206 of 29 June 1964 and Decree 09/55 of 3 December 2009 (INPP); interministerial rate order after 1984 not read; rates by headcount from PwC Worldwide Tax Summaries, Congo, Democratic Republic of the, Individual - Other taxes, social security section: last reviewed 15 October 2024 (copy of 2025-11-14) and the same rates on the page last reviewed 21 April 2026; 51 to 300 employees: 2 %" }, { rateBp := 100, tests := [.employeesAtLeast 301], ifUnknown := .gradeC, statute := "Ordonnance-loi 206 of 29 June 1964 and Decree 09/55 of 3 December 2009 (INPP); interministerial rate order after 1984 not read; rates by headcount from PwC Worldwide Tax Summaries, Congo, Democratic Republic of the, Individual - Other taxes, social security section: last reviewed 15 October 2024 (copy of 2025-11-14) and the same rates on the page last reviewed 21 April 2026; more than 300 employees: 1 %" }] }

def inpp : Family :=
  inppLevy.family

def inppT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 40}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT0 []).map (·.due)) == [30000]
def inppT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 120}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT1 []).map (·.due)) == [20000]
def inppT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t2\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t2\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000, \"employerEmployees\": 400}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT2 []).map (·.due)) == [10000]
def inppT3 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t3\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t3\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 1000000}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT3 []).map (·.due)) == []
def inppT4 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c4\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 10000000, \"employees\": 40}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT4 []).map (·.due)) == [300000]
def inppT5 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"c5\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"payroll\": 10000000, \"employees\": 301}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((inpp.run [] inppT5 []).map (·.due)) == [100000]

def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["ONEM: 2018 art. 1 supplies 0.2% before 25 September 2025; 2025 arts. 1, 6 and 10 supply 0.5% thereafter and for contributions unpaid at commencement. date identifies a remuneration event; onemUnpaidAtCommencement=true identifies outstanding contributions. Without date, annual pay is spread uniformly over calendar days, not inferred actual monthly payments. Employer exemptions, individual adult payment dates and penalties are not modelled (incomplete)."] else []) ++ inppLevy.unknown g

end CdGlobal
