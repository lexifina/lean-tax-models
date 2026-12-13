import DeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import DeGlobal.FamilyIds

/-!
# DE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: gesetze-im-internet.de (official, BMJ/juris): SGB V §§ 241, 242a, 249, SGB XI § 58, SGB VI §§ 158, 168, 287, SGB III §§ 341, 346 as captured by the Internet Archive between 2025-02-15 and 2025-11-18 (`de/law/ssc_sgb_*`); SGB XI § 55, PBAV 2025 and SVBezGrV 2025 live (`ssc_sgb_11___55`, `ssc_pbav_2025`, `ssc_svbezgrv_2025`).
* SGB V § 241: "Der allgemeine Beitragssatz beträgt 14,6 Prozent der beitragspflichtigen Einnahmen der Mitglieder."; § 249 (1): Beschäftigte "und ihre Arbeitgeber tragen die nach dem Arbeitsentgelt zu bemessenden Beiträge jeweils zur Hälfte"
* SGB VI § 287 (1): "Der Beitragssatz in der allgemeinen Rentenversicherung ist bis zum Jahr 2025 abweichend von § 158 auf mindestens 18,6 Prozent festzusetzen"
* PBAV 2025 § 1 (1): "Der Beitragssatz nach § 55 Absatz 1 Satz 1 des Elften Buches Sozialgesetzbuch wird zum 1. Januar 2025 auf 3,6 Prozent ... festgesetzt"; SGB XI § 58 (1): "jeweils zur Hälfte"
* SGB III § 341 (2): "Der Beitragssatz beträgt 2,6 Prozent." (4): Beitragsbemessungsgrenze der allgemeinen Rentenversicherung; § 346 (1): "je zur Hälfte"
* SVBezGrV 2025 § 2 (2): Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 SGB V "für das Jahr 2025 auf 66 150 Euro"; § 4 (1) Nr. 1: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich"

## FT review (2026-11-21, third pass): Minijob employer contributions
gesetze-im-internet.de, fetched 2026-11-21 (`de/law/sgb_6___172.html`, `sgb_5___249b.html`, `sgb_4___8.html`,
`milov4___1.html`; `ssc_sgb_6___168.txt` already held):
* **SGB IV § 8 (1) Nr. 1**: a geringfügige Beschäftigung where "das Arbeitsentgelt aus dieser Beschäftigung regelmäßig
  die Geringfügigkeitsgrenze nicht übersteigt"; **(1a)**: the limit "wird berechnet, indem der Mindestlohn mit 130
  vervielfacht, durch drei geteilt und auf volle Euro aufgerundet wird". **MiLoV4 § 1 Nr. 2**: "ab 1. Januar 2025 12,82
  Euro brutto je Zeitstunde": 12,82 x 130 / 3 = 555,53, rounded up 556 euro a month, 6 672 euro a year.
* **SGB VI § 168 (1) Nr. 1b**: for "Personen, die gegen Arbeitsentgelt geringfügig versicherungspflichtig beschäftigt
  werden, von den Arbeitgebern in Höhe des Betrages, der 15 vom Hundert des der Beschäftigung zugrunde liegenden
  Arbeitsentgelts entspricht"; **§ 172 (3)**: the same 15 % where the employee is exempted (§ 6 (1b)) or versicherungsfrei
  (§ 5 (4)).
* **SGB V § 249b Satz 1**: "Der Arbeitgeber einer Beschäftigung nach § 8 Abs. 1 Nr. 1 des Vierten Buches hat für
  Versicherte, die in dieser Beschäftigung versicherungsfrei oder nicht versicherungspflichtig sind, einen Beitrag in
  Höhe von 13 vom Hundert des Arbeitsentgelts dieser Beschäftigung zu tragen."
* No Pflege- or Arbeitslosenversicherung (SGB XI § 20 / SGB III § 27 (2): geringfügig Beschäftigte not insured).
An adult whose annual wages are at most 6 672 euro is read as holding one regular Minijob (wages spread evenly).

FT review 5 (2026-11-21): **Insolvenzgeldumlage** (gesetze-im-internet.de, fetched 2026-11-21, `de/law/sgb3_358.html`,
`sgb3_360.html`): SGB III § 358 (1) "Die Mittel für die Zahlung des Insolvenzgeldes werden durch eine monatliche Umlage
von den Arbeitgebern aufgebracht" (the Bund, Länder, Gemeinden, insolvency-proof public bodies "und private Haushalte
werden nicht in die Umlage einbezogen"); (2) on the Arbeitsentgelt "nach dem die Beiträge zur gesetzlichen
Rentenversicherung ... bemessen werden" (so up to the RV ceiling, 96 600 euro); § 360 "Der Umlagesatz beträgt 0,15
Prozent" (the footnote lists InsoGeldFestV for 2022, 2023 and 2024 only: no § 361 Verordnung for 2025, so 0,15 %).
Paid with the Gesamtsozialversicherungsbeitrag to the Bundesagentur (§ 359), it finances the Insolvenzgeld: OECD 2200
(Interpretative Guide §40-41). The employer of a household's wages is read as a private business (not a private
household, not a public body), as for the Minijob reading of SGB IV § 8 (1) Nr. 1.
-/

namespace DeGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "Rentenversicherung (Arbeitgeberanteil)", sched := Schedule.flat 930, ceiling := 96600 }) ⟨"DeGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Krankenversicherung (Arbeitgeberanteil, allgemeiner Beitragssatz)", sched := Schedule.flat 730, ceiling := 66150 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := Contribution.withContribId ( { name := "Pflegeversicherung (Arbeitgeberanteil)", sched := Schedule.flat 180, ceiling := 66150 }) ⟨"DeGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := Contribution.withContribId ( { name := "Arbeitslosenversicherung (Arbeitgeberanteil)", sched := Schedule.flat 130, ceiling := 96600 }) ⟨"DeGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
/-- SGB III § 358 (2), § 360: 0,15 % of the RV Arbeitsentgelt (no InsoGeldFestV for 2025). -/
def c4 : Contribution := Contribution.withContribId ( { name := "Insolvenzgeldumlage", sched := Schedule.flat 15, ceiling := 96600 }) ⟨"DeGlobal.Social.c4"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide

/-- SGB V §§ 242a, 249(1): the published 2025 average supplement is 2.5%, shared equally.
Official GKV-Spitzenverband history read 2026-11-26:
https://www.gkv-spitzenverband.de/krankenversicherung/zusatzbeitragssatz-36848.html
This is the same published-average assumption as employee PIT, not an insurer-specific rate.
Keep c1 unchanged because the separate 2026 module imports that general-rate definition. -/
def c1_2025 : Contribution := Contribution.withContribId (
  { c1 with name := "Krankenversicherung (Arbeitgeberanteil, einschliesslich durchschnittlichem Zusatzbeitrag)", sched := Schedule.flat 855 }) ⟨"DeGlobal.Social.c1_2025"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_2025_valid : TaxKernel.Contribution.wf c1_2025 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "SGB VI § 287 (1) Satz 2 (mindestens 18,6 Prozent bis 2025), § 168 (1) Nr. 1 (je zur Hälfte); SVBezGrV 2025 § 4 (1) Nr. 1: 96 600 Euro"),  (c1_2025, .sscEmployer, "SGB V §§ 241, 242a, 249 (1): 14,6 + 2,5 Prozent (2025 published average), jeweils zur Hälfte; SVBezGrV 2025 § 2 (2): 66 150 Euro (§ 223 (3))"),  (c2, .sscEmployer, "SGB XI § 55 (1), (2); PBAV 2025 § 1 (1): 3,6 Prozent ab 1.1.2025; § 58 (1) (jeweils zur Hälfte)"),  (c3, .sscEmployer, "SGB III § 341 (2) 2,6 Prozent, (4); § 346 (1) (je zur Hälfte); § 346 (3) (Arbeitgeberhälfte bei Altersversicherungsfreiheit ab 2022)"),  (c4, .sscEmployer, "SGB III § 358 (1), (2) (Arbeitsentgelt der Rentenversicherung), § 360: Umlagesatz 0,15 Prozent (no InsoGeldFestV for 2025)")]

/-- SGB IV § 8 (1a) with MiLoV4 § 1 Nr. 2 (12,82 euro x 130 / 3, rounded up): 556 euro a month in 2025 -/
def minijobAnnual : Int := 12 * 556
def m0 : Contribution := { name := "Rentenversicherung (Arbeitgeber, geringfügige Beschäftigung)", sched := Schedule.flat 1500 }

-- provenance: property (well-formedness of the parameter record)
theorem m0_valid : TaxKernel.Contribution.wf m0 = true := by decide
def m1 : Contribution := { name := "Krankenversicherung (Arbeitgeber, geringfügige Beschäftigung)", sched := Schedule.flat 1300 }

-- provenance: property (well-formedness of the parameter record)
theorem m1_valid : TaxKernel.Contribution.wf m1 = true := by decide
/-- AAG §§ 1(1), 3(1), 7: U1 depends on the employer's participation, not the employee's household size.
Minijob-Zentrale Abgabenentwicklung (fetched 2026-11-26,
SHA256 e52aeda34043bfa1e3155feed8df5a513b3833a716881eda83be40dc7bd72768): "01.01.2025 ... U1 ... 1,1 Prozent". -/
def mU1 : Contribution := Contribution.withContribId ( { name := "Umlage U1 (geringfügige Beschäftigung, 2025)", sched := Schedule.flat 110 }) ⟨"DeGlobal.Social.mU1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem mU1_valid : TaxKernel.Contribution.wf mU1 = true := by decide
/-- AAG § 7 (1)+(2), § 1 (2): U2 applies to ALL employers without size restriction ("erstatten den Arbeitgebern in
vollem Umfang"); Minijob-Zentrale Abgabenentwicklung: "01.01.2025 ... U2 ... 0,22 Prozent". -/
def mU2 : Contribution := Contribution.withContribId ( { name := "Umlage U2 (geringfügige Beschäftigung)", sched := Schedule.flat 22 }) ⟨"DeGlobal.Social.mU2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem mU2_valid : TaxKernel.Contribution.wf mU2 = true := by decide
def minijob : List (Contribution × String) :=
  [(m0, "SGB VI § 168 (1) Nr. 1b, § 172 (3): 15 vom Hundert des Arbeitsentgelts (Minijob, SGB IV § 8 (1) Nr. 1; 556 Euro monatlich 2025)"),  (m1, "SGB V § 249b Satz 1: 13 vom Hundert des Arbeitsentgelts (Minijob, SGB IV § 8 (1) Nr. 1)"),  (c4, "SGB III § 358 (1), (2), § 360: Insolvenzgeldumlage 0,15 Prozent (Minijob: the RV Arbeitsentgelt, SGB VI § 168 (1) Nr. 1b)"),  (mU1, "AAG § 7 (1)+(2), § 1 (1), § 3 (1): Umlage U1 1,1 Prozent (2025, gewerbliche Minijobs; Minijob-Zentrale Abgabenentwicklung, fetched 2026-11-26, SHA256 e52aeda3)"),  (mU2, "AAG § 7 (1)+(2), § 1 (2): Umlage U2 0,22 Prozent (alle Arbeitgeber; Minijob-Zentrale Abgabenentwicklung, fetched 2026-11-26, SHA256 e52aeda3)")]

/-- SGB IV §20(2a), formulas in BGBl I 2022 p.1988; SGB VI §168(1)1d,
SGB III §346(1a), SGB V §249(3), SGB XI §58(5): total on the reduced base
less the employee share on the separate employee base. G=556, upper bound=2000/month.
F=28/41.9 rounded to four decimals is 0.6683 in 2025. Annual equal-pay approximation,
cent rounding before the existing whole-euro output. Apprentices and Saxony are outside scope.
https://www.gesetze-im-internet.de/sgb_4/__20.html -/
def transitionalBasesCents (w : Int) : Int × Int :=
  let excess := 100 * (w - minijobAnnual)
  let total := divR .halfUp (6683 * (100 * minijobAnnual) * 1444
    + (2000 * 10000 - 556 * 6683) * excess) (10000 * 1444)
  let employee := divR .halfUp (2000 * excess) 1444
  (total, employee)

/-- BVV §1(2): "Das Gesamtergebnis wird auf zwei Dezimalstellen berechnet";
"die zweite Dezimalstelle wird um 1 erhöht" at a third digit of 5 to 9.
Keep contribution ticks, floors, ceilings and the existing annual equal-pay
Minijob approximation. Round each equal-pay month in cents, add twelve months,
then project once to the nearest whole ledger unit. This projection is not
statutory euro collection.
BVV amendments2025I63 Art6b and2025I355 Art23 affect only §8 records, not §1;
both2025/2026 source/version/condition proof: owners/DE/EMPLOYER_ROUND27_LAW_READY.json.
Actual monthly payroll and contribution-day facts remain outside this approximation. -/
def minijobAnnualCents (c : Contribution) (w : Int) : Int :=
  12 * divR .halfUp (c.ticks w) (12 * (BP / 100))

def minijobAmount (c : Contribution) (w : Int) : Int :=
  divR .halfUp (minijobAnnualCents c w) 100

/-- BVV §1(1),(2): retain each monthly cent result. For the whole-euro ledger round the worker's
annual sum once and assign the residual euros to the largest cent remainders, in list order on ties. -/
def minijobHouseholdCharges (parts : List (Contribution × String)) (wage : Int) (event : String) : List Charge :=
  let cents := parts.map fun part => minijobAnnualCents part.1 wage
  let extras := (divR .halfUp (isum (cents.map (· % 100))) 100).toNat
  let ranked := cents.zipIdx.mergeSort (fun left right => decide (left.1 % 100 ≥ right.1 % 100))
  let recipients := (ranked.take extras).map (·.2)
  (parts.zip cents).zipIdx.map fun (((contribution, statute), exact), index) =>
    let amount := exact / 100 + (if recipients.contains index then 1 else 0)
    flatCharge .sscEmployer contribution.name amount (base := wage) (event := event) (level := .social)
      (bearer := .employer) (statute := statute)

/-- BVV §1(1),(2): add equal workers' monthly-cent contributions before
projecting the company total to the integer ledger. Applied to regular wages. -/
def employerCompanyRegular (c : Contribution) (w n : Int) : Int :=
  let monthlyCents := divR .halfUp (c.ticks w) (12 * (BP / 100))
  divR .halfUp (n * 12 * monthlyCents) 100

def employerAmount2025 (c : Contribution) (w : Int) (rvExempt : Bool := false)
    (avExempt : Bool := false) : Int :=
  if minijobAnnual < w && w ≤ 24000 then
    let (totalBase, employeeBase) := transitionalBasesCents w
    if c.isContrib c4 then
      -- SGB III §358(2): the RV assessment base also governs this levy.
      divR .down (c.sched.topRate * totalBase) (100 * BP)
    else if (rvExempt && c.isContrib c0) || (avExempt && c.isContrib c3) then
      -- SGB VI§172(1), DRV GRA§172(02Feb2024)§7.2: half RV on BE for
      -- an RV-exempt ordinary employee after the retirement age.
      -- Sources/conditions: RV_EXEMPT_ROUND28_LAW_READY.json.
      -- SGB III§346(3), from2022: "die Hälfte des Beitrages" also for AV
      -- after the retirement age; §344(4) applies BE to transitional wages.
      -- Existing age proxy and both-year scope: AV_EXEMPT_ROUND28_LAW_READY.json.
      divR .down (divR .halfUp (c.sched.topRate * totalBase) BP) 100
    else
      let totalCents := 2 * divR .halfUp (c.sched.topRate * totalBase) BP
      let employeeCents := divR .halfUp (c.sched.topRate * employeeBase) BP
      divR .down (max 0 (totalCents - employeeCents)) 100
  -- BVV § 1(1), (2), § 2(1): round each equal-pay month in cents.
  else minijobAmount c w

/-- AAG §§ 3(1), 7(1): only participating employers pay U1. Absent a determination,
retain the existing small-employer assumption, not an inference from household size. -/
def householdU1Applies (g : CanonGlobal) (idx : Nat) : Bool :=
  let adult := (TaxKernel.K.«adults».arr g.household.raw)[idx]?.getD Lean.Json.null
  adult.getObjValD TaxKernel.K.«deCommercialMinijobU1Eligible».name != Lean.Json.bool false

/-- SvEV §1(1) Nr.9: include the contributory portion not already in taxable pay. -/
def employerPensionPayrollOnly (g : CanonGlobal) (idx : Nat) : Int :=
  if g.year != 2025 && g.year != 2026 then 0 else
  let adult := (TaxKernel.K.«adults».arr g.household.raw)[idx]?.getD Lean.Json.null
  max 0 (min (TaxKernel.K.«employerPensionContribution».int adult) (TaxKernel.K.«dePensionPayrollOnly».int adult))

/-- SGB VII §§150(1), 153(1)–(2), 85(2): the employer pays on each insured worker's
earnings, “bis zur Höhe des Höchstjahresarbeitsverdienstes”: “das Zweifache der ...
maßgebenden Bezugsgröße”, absent a higher Satzung ceiling. The input is the assessed
employer rate as a fraction, not a national average. -/
def accidentCharges (g : CanonGlobal) : List Charge := Id.run do
  if g.entity != .household then return []
  let ceiling : Int ← match g.year with
    | 2025 => pure (2 * 44940) -- SVBezGrV 2025 §1: “44 940 Euro”.
    | 2026 => pure (2 * 47460) -- SVBezGrV 2026 §1; GKV 2026: “Bezugsgröße - jährlich 47.460,00”.
    | _ => return []
  let .num rate := g.household.raw.getObjValD TaxKernel.K.«deAccidentInsuranceRate».name | return []
  if rate.mantissa ≤ 0 then return []
  let denominator := (10 : Int) ^ rate.exponent
  return g.household.adults.zipIdx.filterMap fun (member, idx) =>
    let wage := member.wages + employerPensionPayrollOnly g idx
    if wage ≤ 0 then none else
      some (charge .sscEmployer "Gesetzliche Unfallversicherung" wage (min ceiling)
        (fun base => divR .halfUp (base * rate.mantissa) denominator)
        (event := s!"adult {idx + 1}") (level := .social) (bearer := .employer)
        (statute := "SGB VII §§ 150 Abs. 1, 153 Abs. 1–2, 85 Abs. 2"))

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (member, i) =>
    let a : Adult := { member with wages := member.wages + employerPensionPayrollOnly g i }
    if a.wages ≤ 0 then [] else
    if a.wages ≤ minijobAnnual then
      minijobHouseholdCharges (minijob.filter (fun (c, _) => !c.isContrib mU1 || g.year != 2025 || householdU1Applies g i))
        a.wages s!"adult {i + 1}"
    else
    -- SGB V §5(5), SGB XI §20: the same confirmed principal status
    -- controls employer KV/PV; income equality alone does not decide it.
    let incomeEstimate : Bool := a.selfEmployment > a.wages && a.pension ≤ 0
    let person := (TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null
    let principal := if g.year != 2025 && g.year != 2026 then incomeEstimate else
      match person.getObjVal? TaxKernel.K.«voluntaryGkvMainSelfEmployment».name with
      | .ok (.bool b) => b && a.pension ≤ 0
      | _ => incomeEstimate
    (contribs.filter (fun (c, _, _) => !principal ||
      (!c.isContrib c1_2025 && !c.isContrib c2))).map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => employerAmount2025 c x (a.age ≥ 67 && a.pension > 0) (a.age ≥ 67)) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let cs := if avg ≤ minijobAnnual then
    -- AAG §§ 1, 3, 7, 11: company U1/U2 are calculated once by
    -- MinijobLevies from the confirmed statutory participation flags.
    (minijob.filter (fun (c, _) => !c.isContrib mU1 && !c.isContrib mU2)).map
      (fun (c, st) => (c, Oecd.sscEmployer, st)) else contribs
  cs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id
      (fun _ => if avg > 24000 then employerCompanyRegular c avg n
        else n * (if avg ≤ minijobAnnual then minijobAmount c avg else employerAmount2025 c avg))
      (event := "payroll") (level := .social) (statute := st)

def comparisonFlag := "--euromod-2025-employer"

private def onlyComparisonKeys (record : Lean.Json) (keys : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all (fun field => keys.contains field.1)
  | _ => false

private def absentOr (record : Lean.Json) (key : String) (value : Lean.Json) : Bool :=
  match record.getObjVal? key with
  | .ok actual => actual == value
  | .error _ => true

private def wageProjection? (record home : Lean.Json) : Option Int := do
  guard (absentOr record "entity" (.str "household") && absentOr record "year" (Lean.toJson (2025 : Int)) &&
    (record.getObjVal? TaxKernel.K.«date».name).isOk == false &&
    absentOr home "year" (Lean.toJson (2025 : Int)) && absentOr home "married" (.bool false) &&
    absentOr home "children" (.arr #[]))
  let [adult] := (TaxKernel.K.«adults».arr home).toList | none
  guard (["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"].all
      (fun key => absentOr home key (Lean.toJson (0 : Int))) &&
    ["selfEmployment", "pension"].all (fun key => absentOr adult key (Lean.toJson (0 : Int))))
  let age := TaxKernel.K.«age».int adult
  let wages := TaxKernel.K.«wages».int adult
  guard (adult.getObjValD TaxKernel.K.«age».name == Lean.toJson age && 18 ≤ age && age < 67 &&
    adult.getObjValD TaxKernel.K.«wages».name == Lean.toJson wages && 0 ≤ wages)
  return wages

private def comparisonWage? (g : CanonGlobal) : Option Int := do
  let home := g.household.raw
  let [adult] := (TaxKernel.K.«adults».arr home).toList | none
  guard (g.year == 2025 && g.entity == .household &&
    onlyComparisonKeys g.raw ["id", "entity", "year", "schema", "household"] &&
    onlyComparisonKeys home ["id", "year", "adults", "married", "children", "interest", "dividends",
      "capitalGains", "rentalIncome", "charitable", "pensionContributions"] &&
    onlyComparisonKeys adult ["id", "age", "wages", "selfEmployment", "pension"])
  wageProjection? g.raw home

/-- JRC Germany 2025 §2.7.1, tables 2.20–21: “Statutory accident insurance ... 1.120”
is an ex-post average, not an assessment under SGB VII §153. J2.0+ DE_2025 tscer_de:
“tscerpi_s + tscerhl_s + tscerci_s + tscerui_s + tscerac_s”; no insolvency/U1/U2.
“556#m”, “2000#m”, “0.6683”: the transition uses two distinct bases, before rounding. -/
private def comparisonEmployerUnits2025 (units wages : Int) : Int :=
  let accident := 112 * wages
  if wages ≤ minijobAnnual then divR .halfUp (units * (m0.sched.topRate + m1.sched.topRate) * wages) BP
  else if wages ≤ 24000 then
    let span := 24000 - minijobAnnual
    let excess := wages - minijobAnnual
    let totalBase := 6683 * minijobAnnual * span + (BP * 24000 - 6683 * minijobAnnual) * excess
    let employeeBase := BP * 24000 * excess
    let employerRate := c0.sched.topRate + c1_2025.sched.topRate + c2.sched.topRate + c3.sched.topRate
    divR .halfUp (units * (employerRate * (2 * totalBase - employeeBase) + accident * BP * span)) (BP * BP * span)
  else
    divR .halfUp (units * (c0.ticks wages + c1_2025.ticks wages + c2.ticks wages + c3.ticks wages + accident)) BP

private def comparisonEmployer2025 := comparisonEmployerUnits2025 1

/-- JRC DE_2025 §2.7.1, not an SGB VII §153 assessment. Other employer facts do not alter a wage-only illustration. -/
def withEmployerComparison (record : Lean.Json) (answer : String) : String := Id.run do
  let some wages := wageProjection? record (record.getObjValD TaxKernel.K.«household».name) | return answer
  let .ok result := Lean.Json.parse answer | return answer
  let .ok (.arr _) := result.getObjVal? TaxKernel.K.«taxes».name | return answer
  let amount : Lean.Json := .num ⟨comparisonEmployerUnits2025 100 wages, 2⟩
  let series := Lean.Json.mkObj [("tscer_s", amount), ("unit", .str "EUR/year"),
    ("basis", .str "JRC DE_2025 §2.7.1: wage-only illustration, full-year equal pay, ordinary statutory insurance, average accident rate; excludes insolvency, U1 and U2")]
  return (result.setObjVal! TaxKernel.K.«comparisons».name (Lean.Json.mkObj [("euromodDE2025", series)])).compress

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some DeGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer],
     run := fun args g prev =>
       if let some wages := (if args.contains comparisonFlag then comparisonWage? g else none) then
         [charge .sscEmployer "EUROMOD DE_2025: Arbeitgeberbeiträge (tscer_s)" wages id comparisonEmployer2025
           (event := "adult 1") (level := .social) (bearer := .employer)
           (statute := "JRC Germany 2025 §2.7.1, tables 2.20–2.21; comparison only, not an SGB VII §153 assessment")]
       else householdCharges g ++ accidentCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["DE 2200/3000: 2025 (SVBezGrV 2025, PBAV 2025; SGB texts captured 2025)"]

set_option linter.unusedVariables false in
private def statutoryUnsupported (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then (if g.year == 2025 then ["Employer KV uses the published 2025 average Zusatzbeitrag 2.5%, shared equally; individual insurer rates, regular-job U1/U2 and Sachsen PV split are not modelled. Transitional employment uses SGB IV §20(2a), annual equal pay; apprentices are outside scope."] else ["Employer KV uses the published 2026 average Zusatzbeitrag 2.9% (BMG 7.11.2025), shared equally; individual insurer rates, regular-job U1/U2 (each Krankenkasse's Satzung, AAG §§ 7, 9) and the Sachsen PV split (§ 58 (3)) not modelled"]) else [])
  ++ (if g.entity == .household && g.household.adults.any (fun a => a.wages > 0) then ["Unfallversicherung uses a supplied employer rate and the statutory ceiling for 2025/2026; insurer-specific bylaw limits are not modelled."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["Insolvenzgeldumlage: the employer read as a private business (SGB III § 358 (1) exempts public bodies and private households)"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if !args.contains comparisonFlag then statutoryUnsupported g
  else if (comparisonWage? g).isSome then
    ["EUROMOD DE_2025 employer comparison: single adult, full-year equal pay, ordinary statutory insurance, average accident rate; no insolvency/U1/U2 in tscer_s. Not an employer-specific assessment."]
  else ["EUROMOD DE_2025 employer comparison unavailable for this year or input; statutory employer treatment retained."] ++ statutoryUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c1_2025.amount 50000 == 4275
#guard c1_2025.amount 200000 == 5655
#guard transitionalBasesCents 24000 == (2400000, 2400000)
#guard employerAmount2025 c1_2025 24000 == 2052
#guard c0.amount 50000 == 4650
#guard c0.amount 200000 == 8983
#guard c1.amount 50000 == 3650
#guard c1.amount 200000 == 4828
#guard c2.amount 50000 == 900
#guard c2.amount 200000 == 1190
#guard c3.amount 50000 == 650
#guard c3.amount 200000 == 1255
#guard m0.amount 6000 == 900
#guard m1.amount 6000 == 780
#guard minijobAnnual == 6672
#guard c4.amount 50000 == 75
#guard c4.amount 200000 == 144
#guard c4.amount 6000 == 9

end DeGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/ssc_svbezgrv_2025.txt, SvBezGrV 2025 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2025 auf 66 150 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 96,600; earnings above 96,600 add nothing, 96,599 counts less
#guard DeGlobal.Social.c0.ticks 96601 == DeGlobal.Social.c0.ticks 96600 && DeGlobal.Social.c0.ticks 193200 == DeGlobal.Social.c0.ticks 96600
#guard decide (DeGlobal.Social.c0.ticks 96599 < DeGlobal.Social.c0.ticks 96600)
-- provenance: statute (law/ssc_svbezgrv_2025.txt, SvBezGrV 2025 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2025 auf 66 150 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 96,600; earnings above 96,600 add nothing, 96,599 counts less
#guard DeGlobal.Social.c3.ticks 96601 == DeGlobal.Social.c3.ticks 96600 && DeGlobal.Social.c3.ticks 193200 == DeGlobal.Social.c3.ticks 96600
#guard decide (DeGlobal.Social.c3.ticks 96599 < DeGlobal.Social.c3.ticks 96600)
-- provenance: statute (law/ssc_svbezgrv_2025.txt, SvBezGrV 2025 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2025 auf 66 150 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 96,600; earnings above 96,600 add nothing, 96,599 counts less
#guard DeGlobal.Social.c4.ticks 96601 == DeGlobal.Social.c4.ticks 96600 && DeGlobal.Social.c4.ticks 193200 == DeGlobal.Social.c4.ticks 96600
#guard decide (DeGlobal.Social.c4.ticks 96599 < DeGlobal.Social.c4.ticks 96600)
-- provenance: statute (law/ssc_svbezgrv_2025.txt, SvBezGrV 2025 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2025 auf 66 150 Euro festgesetzt" (KV: SGB V § 223 (3), PV: SGB XI § 55 (2) take the § 6 (7) limit), quoted): ceiling 66,150; earnings above 66,150 add nothing, 66,149 counts less
#guard DeGlobal.Social.c1.ticks 66151 == DeGlobal.Social.c1.ticks 66150 && DeGlobal.Social.c1.ticks 132300 == DeGlobal.Social.c1.ticks 66150
#guard decide (DeGlobal.Social.c1.ticks 66149 < DeGlobal.Social.c1.ticks 66150)
-- provenance: statute (law/ssc_svbezgrv_2025.txt, SvBezGrV 2025 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 96 600 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2025 auf 66 150 Euro festgesetzt" (KV: SGB V § 223 (3), PV: SGB XI § 55 (2) take the § 6 (7) limit), quoted): ceiling 66,150; earnings above 66,150 add nothing, 66,149 counts less
#guard DeGlobal.Social.c2.ticks 66151 == DeGlobal.Social.c2.ticks 66150 && DeGlobal.Social.c2.ticks 132300 == DeGlobal.Social.c2.ticks 66150
#guard decide (DeGlobal.Social.c2.ticks 66149 < DeGlobal.Social.c2.ticks 66150)
-- B4 contribution ceiling statute tests: end
