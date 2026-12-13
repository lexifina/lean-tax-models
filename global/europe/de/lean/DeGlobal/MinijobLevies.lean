import DeGlobal.Model
import DeGlobal.Y2026.Social
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Germany: employer-expense levies for confirmed commercial Minijobs

AAG §§ 1(2), 7(1)-(2), 11(2), official text fetched 2026-11-26:
https://www.gesetze-im-internet.de/aufag/__7.html
"Die Mittel zur Durchführung der U1- und U2-Verfahren werden von den am Ausgleich
beteiligten Arbeitgebern jeweils durch gesonderte Umlagen aufgebracht";
"in einem Prozentsatz des Entgelts ... nach dem die Beiträge zur gesetzlichen
Rentenversicherung ... bemessen werden oder ... zu bemessen wären".
Minijob-Zentrale official history, fetched 2026-11-26:
https://www.minijob-zentrale.de/SharedDocs/Downloads/DE/Broschueren_Merkblaetter/gewerblich/Entwicklung_Abgaben_Gewerbe_HHS.pdf?__blob=publicationFile
SHA256 e52aeda34043bfa1e3155feed8df5a513b3833a716881eda83be40dc7bd72768,
"Gewerbliche Minijobs", columns "seit ... U2": "01.01.2025 ... 0,22",
"01.01.2026 ... 0,22"; "Alle Angaben in Prozent des Arbeitsentgelts".
U1 columns: "01.01.2025 ... 1,1", "01.01.2026 ... 0,8".
AAG §1(1): "nicht mehr als 30 Arbeitnehmer und Arbeitnehmerinnen";
§3(1): "in dem letzten Kalenderjahr ... mindestens acht Kalendermonaten".
The employer page states "Die Umlage 2 ist immer Pflicht – unabhängig von der
Betriebsgröße ... unabhängig vom Geschlecht".

The optional flags `deCommercialMinijobU1Eligible` and
`deCommercialMinijobU2Eligible` affirm the statutory participation and ordinary
regular-pay conditions for each adult's employer, or all employees of a company
payroll. For a worker's household, an explicit negative U1 determination excludes
that employer's U1; without a determination the base family assumes participation.
For company payroll, only affirmative flags add the respective levy.
Scope also follows Social's existing ordinary commercial, equal-monthly-pay Minijob
interpretation (SGB IV §8(1) Nr.1); the household record is the employee's household.
AAG §11(2) excluded agricultural family work, foreign military establishments,
subsidised training and workshop relations are outside this ordinary-employment
interpretation. Non-commercial household employers and short-term work are outside
scope. U1 needs the §3 prior-year participation determination and §11 exceptions;
no U1 is inferred from a current employee count. U1 confirmation also affirms
that §7(2) excluded short contracts and one-off remuneration are absent.
-/
namespace DeGlobal.MinijobLevies
open TaxKernel TaxKernel.Global

/-- Published U2: 0,22 Prozent for both calendar years, quoted above. -/
def u2 : Contribution := Contribution.withContribId (
  { name := "Umlage U2 (geringfügige Beschäftigung)", sched := Schedule.flat 22 }) ⟨"DeGlobal.Social.mU2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem u2_valid : TaxKernel.Contribution.wf u2 = true := by decide

/-- Published U1: 1,1 Prozent in 2025; 0,8 Prozent in 2026, quoted above. -/
def u1 (g : CanonGlobal) : Contribution :=
  { name := "Umlage U1 (geringfügige Beschäftigung)",
    sched := Schedule.flat (if g.year == 2026 then 80 else 110) }

def annualLimit (g : CanonGlobal) : Int :=
  if g.year == 2026 then DeGlobal.Y2026.Social.minijobAnnual else DeGlobal.Social.minijobAnnual

def supportedYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def levy (g : CanonGlobal) (c : Contribution) (w : Int) (ev : String) (n : Int := 1) : Charge :=
  charge .sscEmployer c.name (n * w) id (fun _ => n * c.amount w)
    (event := ev) (level := .social) (bearer := .employer)
    (statute := if c.isContrib u2 then
      "AAG §§ 1(2), 7(1)-(2), 11(2); Minijob-Zentrale Abgabenentwicklung: U2 0,22 Prozent ab 1.1.2025 und ab 1.1.2026; confirmed ordinary commercial participation"
      else if g.year == 2026 then
        "AAG §§ 1(1), 3, 7(1)-(2), 11; Minijob-Zentrale Abgabenentwicklung: U1 0,8 Prozent ab 1.1.2026; confirmed participation and regular-pay assessment base"
      else "AAG §§ 1(1), 3, 7(1)-(2), 11; Minijob-Zentrale Abgabenentwicklung: U1 1,1 Prozent ab 1.1.2025; confirmed participation and regular-pay assessment base")

-- Household U1/U2 remain in the base Social family under its existing
-- participation assumption. Company base families exclude these two
-- levies; this is their sole calculation, conditional on the statutory
-- participation flags (AAG §§ 1, 3, 7, 11).
def charges (g : CanonGlobal) (j : Lean.Json) (w : Int) (ev : String) (n : Int := 1) : List Charge :=
  -- Household path: U1/U2 already in base family (DeGlobal.Social.minijob / Y2026.Social.minijob26).
  if g.entity != .company then [] else
  (if TaxKernel.K.«deCommercialMinijobU1Eligible».bool j then [levy g (u1 g) w ev n] else []) ++
  (if TaxKernel.K.«deCommercialMinijobU2Eligible».bool j then [levy g u2 w ev n] else [])

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !supportedYear g then [] else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages && a.wages ≤ annualLimit g)).flatMap
      fun (a, i) => charges g ((TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null) a.wages s!"adult {i + 1}"

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !supportedYear g || g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    if 0 < avg && avg ≤ annualLimit g then charges g (g.raw.getObjValD TaxKernel.K.«company».name) avg "payroll" n else []

def family : Family :=
  { name := "2200 confirmed commercial Minijob levies", covers := [.sscEmployer],
    run := fun _ g _ => householdCharges g ++ companyCharges g }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g =>
      let prior := m.unsupported args g
      let hasConfirmed := !(householdCharges g ++ companyCharges g).isEmpty
      let workers := if g.entity == .company || !supportedYear g then [] else
        g.household.adults.zipIdx.filter fun (adult, _) => 0 < adult.wages && adult.wages ≤ annualLimit g
      let missingU1 := workers.any fun (_, idx) =>
        let adult := (TaxKernel.K.«adults».arr g.household.raw)[idx]?.getD Lean.Json.null
        !(adult.getObjValD TaxKernel.K.«deCommercialMinijobU1Eligible».name).getBool?.isOk
      prior ++ (if workers.isEmpty then [] else
        ["Minijob employer contributions assume one regular commercial job and statutory health coverage; private-household employers, short-term jobs and private health cover require separate treatment."]) ++
        (if missingU1 then ["U1: employer participation assumed where its determination under AAG §§ 1(1), 3(1), 7(1) is not supplied; employee household size does not establish participation."] else []) ++
        (if hasConfirmed then
        ["Confirmed commercial Minijob levies: U1/U2 only for affirmative participation flags; equal monthly regular pay, per-employee ceilings and whole-euro charges. Individual employer/employee exceptions require the corresponding flag to be false."]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end DeGlobal.MinijobLevies
