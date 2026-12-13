import DeGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import DeGlobal.FamilyIds

/-!
# Germany 2026: 2200/3000 employer contributions

Sources: `y2026/research/de.json` and the germany-law texts it cites.
* **Beitragsbemessungsgrenzen 2026**, SvBezGrV 2026 § 4 (1) Nr. 1: RV 101 400 € (AV and Insolvenzgeldumlage follow
  the RV Arbeitsentgelt); § 2 (2) / SGB V § 6 (7): KV and PV 69 750 €.
* **RV Beitragssatz 18,6 %** (builder top-up, grade B): SGB VI § 158 (1) changes the rate only when the reserve leaves
  its corridor, and if it is not changed the BMAS announces "das Weitergelten der Beitragssätze"; § 287 (1) S. 3 set
  18,6 % (2019), and germany-law bund/gesetze (2026-11) holds no Beitragssatzverordnung after bsv_2018, so 18,6 %
  continues (the 2026 Weitergeltungs-Bekanntmachung itself was not read).
* KV allgemeiner Beitragssatz 14,6 % (SGB V § 241), PV 3,6 % (PBAV 2025 § 1 (1)), AV 2,6 % (SGB III § 341 (2)),
  Insolvenzgeldumlage 0,15 % (SGB III § 360): unchanged.
* **Minijob**: Geringfügigkeitsgrenze 603 € a month (SGB IV § 8 (1a), MiLoV5: 13,90 € × 130 / 3, rounded up);
  Pauschalbeiträge 15 % / 13 % unchanged.
-/

namespace DeGlobal.Y2026.Social
open TaxKernel TaxKernel.Global DeGlobal.Social

-- Y2026: ceilings 101 400 € (RV, AV, Umlage) and 69 750 € (KV, PV), SvBezGrV 2026
def c0 : Contribution := Contribution.withContribId ( { DeGlobal.Social.c0 with ceiling := 101400 }) ⟨"DeGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
-- f29 correction (2026-11-26): the 2025 fix (ot2) added half the average Zusatzbeitrag to the 2025 key only. 2026:
-- SGB V § 242a (2), BMG-Bekanntmachung of 7.11.2025 (BAnz AT 10.11.2025 B7): durchschnittlicher Zusatzbeitragssatz
-- 2,9 % (the figure this model's 2026 employee side already uses, Y2026/Pit/Years.lean); § 249 (1): half each.
-- Employer share 7,3 % + 1,45 % = 8,75 %.
def c1 : Contribution := Contribution.withContribId ( { DeGlobal.Social.c1 with name := "Krankenversicherung (Arbeitgeberanteil, einschliesslich durchschnittlichem Zusatzbeitrag)", sched := Schedule.flat 875, ceiling := 69750 }) ⟨"DeGlobal.Social.c1_2025"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := Contribution.withContribId ( { DeGlobal.Social.c2 with ceiling := 69750 }) ⟨"DeGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := Contribution.withContribId ( { DeGlobal.Social.c3 with ceiling := 101400 }) ⟨"DeGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := Contribution.withContribId ( { DeGlobal.Social.c4 with ceiling := 101400 }) ⟨"DeGlobal.Social.c4"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "SGB VI § 158 (18,6 %, weitergeltend; no Beitragssatzverordnung after 2018), § 168 (1) Nr. 1; SvBezGrV 2026 § 4 (1) Nr. 1: 101 400 Euro"),
   (c1, .sscEmployer, "SGB V §§ 241, 242a, 249 (1): 14,6 + 2,9 Prozent (2026 published average, BMG 7.11.2025), jeweils zur Hälfte; SGB V § 6 (7), SvBezGrV 2026 § 2 (2): 69 750 Euro"),
   (c2, .sscEmployer, "SGB XI § 55 (1), PBAV 2025 § 1 (1) (3,6 Prozent), § 58 (1) (je zur Hälfte); 69 750 Euro (2026)"),
   (c3, .sscEmployer, "SGB III § 341 (2) (2,6 Prozent), § 346 (1) (je zur Hälfte); § 346 (3) (Arbeitgeberhälfte bei Altersversicherungsfreiheit ab 2022); 101 400 Euro (2026)"),
   (c4, .sscEmployer, "SGB III § 358 (2), § 360: 0,15 Prozent of the RV Arbeitsentgelt (to 101 400 Euro in 2026)")]

-- Y2026: SGB IV § 8 (1a) with MiLoV5 (13,90 € × 130 / 3, rounded up): 603 € a month
def minijobAnnual : Int := 12 * 603

/-- AAG § 7 (1)+(2), § 1 (1), § 3 (1): U1 rate 0,8 Prozent for 2026 (changed from 1,1 %).
Minijob-Zentrale Abgabenentwicklung (fetched 2026-11-26, SHA256 e52aeda34043bfa1e3155feed8df5a513b3833a716881eda83be40dc7bd72768):
"01.01.2026 ... U1 ... 0,8 Prozent". U2 unchanged at 0,22 %. -/
def mU1_26 : Contribution := Contribution.withContribId ( { name := "Umlage U1 (geringfügige Beschäftigung, 2026)", sched := Schedule.flat 80 }) ⟨"DeGlobal.Y2026.Social.mU1_26"⟩

-- provenance: property (well-formedness of the parameter record)
theorem mU1_26_valid : TaxKernel.Contribution.wf mU1_26 = true := by decide

def minijob26 : List (Contribution × String) :=
  [(m0, "SGB VI § 168 (1) Nr. 1b, § 172 (3): 15 vom Hundert des Arbeitsentgelts (Minijob, SGB IV § 8 (1) Nr. 1; 603 Euro monatlich 2026)"),
   (m1, "SGB V § 249b Satz 1: 13 vom Hundert des Arbeitsentgelts (Minijob; 603 Euro monatlich 2026)"),
   -- f29 parity correction (2026-11-26): the levy is on the 2025 minijob list and was missing here. SGB III § 358 (2),
   -- § 360 "Der Umlagesatz beträgt 0,15 Prozent" (held de/law/sgb3_360.html, fetched 2026-11-21: no later Verordnung).
   (c4, "SGB III § 358 (1), (2), § 360: Insolvenzgeldumlage 0,15 Prozent (Minijob: the RV Arbeitsentgelt, SGB VI § 168 (1) Nr. 1b)"),
   -- U1/U2 (2026): AAG § 7 (1)+(2); rates from Minijob-Zentrale Abgabenentwicklung (fetched 2026-11-26, SHA256 e52aeda3).
   (mU1_26, "AAG § 7 (1)+(2), § 1 (1), § 3 (1): Umlage U1 0,8 Prozent (2026; Minijob-Zentrale Abgabenentwicklung)"),
   (DeGlobal.Social.mU2, "AAG § 7 (1)+(2), § 1 (2): Umlage U2 0,22 Prozent (alle Arbeitgeber; Minijob-Zentrale Abgabenentwicklung)")]

/-- f29 parity correction (2026-11-26): the transitional band (ot2's 2025 fix) on the 2026 key. SGB IV § 20 (2a)
(gesetze-im-internet.de/sgb_4/__20.html, fetched 2026-11-26): "F der Faktor, der sich berechnet, indem der Wert 28
Prozent geteilt wird durch den Gesamtsozialversicherungsbeitragssatz des Kalenderjahres ... die Summe der zum 1. Januar
desselben Kalenderjahres geltenden Beitragssätze in der allgemeinen Rentenversicherung, in der sozialen
Pflegeversicherung sowie zur Arbeitsförderung und des um den durchschnittlichen Zusatzbeitragssatz erhöhten allgemeinen
Beitragssatzes in der gesetzlichen Krankenversicherung." 2026: 18,6 + 3,6 + 2,6 + 14,6 + 2,9 = 42,3 %; F = 28 / 42,3 =
0,6619 (four decimals; the BMAS notice in the Bundesanzeiger that publishes F was not fetched: computed from the
rates this model holds for 2026). G = 603 Euro, upper limit 2 000 Euro a month. Same formulas and rounding as the 2025
family (`DeGlobal.Social.transitionalBasesCents`): annual equal pay. -/
def transitionalBasesCents26 (w : Int) : Int × Int :=
  let excess := 100 * (w - minijobAnnual)
  let total := divR .halfUp (6619 * (100 * minijobAnnual) * 1397
    + (2000 * 10000 - 603 * 6619) * excess) (10000 * 1397)
  let employee := divR .halfUp (2000 * excess) 1397
  (total, employee)

def employerAmount2026 (c : Contribution) (w : Int) (rvExempt : Bool := false)
    (avExempt : Bool := false) : Int :=
  if minijobAnnual < w && w ≤ 24000 then
    let (totalBase, employeeBase) := transitionalBasesCents26 w
    if c.isContrib c4 then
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

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (member, i) =>
    let a : Adult := { member with wages := member.wages + employerPensionPayrollOnly g i }
    if a.wages ≤ 0 then [] else
    if a.wages ≤ minijobAnnual then
      -- AAG §§ 3(1), 7(1): confirmed nonparticipation removes only this employer's U1.
      DeGlobal.Social.minijobHouseholdCharges (minijob26.filter (fun (c, _) => !c.isContrib mU1_26 || householdU1Applies g i))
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
      (!c.isContrib c1 && !c.isContrib c2))).map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => employerAmount2026 c x (a.age ≥ 67 && a.pension > 0) (a.age ≥ 67)) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let cs := if avg ≤ minijobAnnual then
    -- AAG §§ 1, 3, 7, 11: company U1/U2 are calculated once by
    -- MinijobLevies from the confirmed statutory participation flags.
    (minijob26.filter (fun (c, _) => !c.isContrib mU1_26 && !c.isContrib DeGlobal.Social.mU2)).map
      (fun (c, st) => (c, Oecd.sscEmployer, st)) else contribs
  cs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id
      (fun _ => if avg > 24000 then employerCompanyRegular c avg n
        else n * (if avg ≤ minijobAnnual then minijobAmount c avg else employerAmount2026 c avg))
      (event := "payroll") (level := .social) (statute := st)

def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some DeGlobal.FamilyIds.fam22003000EmployerContributions, covers := (DeGlobal.Social.families.head?.map (·.covers)).getD [.sscEmployer],
     run := fun _ g _ => householdCharges g ++ accidentCharges g ++ companyCharges g }]

-- 2026 values and the boundary: wages 120 000 €: RV 9,3 % × 101 400 = 9 430,20 (2025: × 96 600 = 8 983,80)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 120000 == 9430
#guard DeGlobal.Social.c0.amount 120000 == 8983
-- KV 7,3 % × 69 750 = 5 091,75 (2025: × 66 150 = 4 828,95)
-- 69 750 x 8,75 % = 6 103,13 (the employee half in Y2026/Model.lean: KV 6103.13)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c1.amount 120000 == 6103
#guard DeGlobal.Social.c1.amount 120000 == 4828
-- below both ceilings: unchanged
#guard c0.amount 50000 == DeGlobal.Social.c0.amount 50000
-- minijob: 7 000 € a year is a minijob in 2026 (≤ 7 236), not in 2025 (> 6 672)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard decide (7000 ≤ minijobAnnual) && !decide (7000 ≤ DeGlobal.Social.minijobAnnual)

end DeGlobal.Y2026.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/svbezgrv_2026_20261211.txt, SvBezGrV 2026 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 101 400 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 auf 69 750 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 101,400; earnings above 101,400 add nothing, 101,399 counts less
#guard DeGlobal.Y2026.Social.c0.ticks 101401 == DeGlobal.Y2026.Social.c0.ticks 101400 && DeGlobal.Y2026.Social.c0.ticks 202800 == DeGlobal.Y2026.Social.c0.ticks 101400
#guard decide (DeGlobal.Y2026.Social.c0.ticks 101399 < DeGlobal.Y2026.Social.c0.ticks 101400)
-- provenance: statute (law/svbezgrv_2026_20261211.txt, SvBezGrV 2026 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 101 400 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 auf 69 750 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 101,400; earnings above 101,400 add nothing, 101,399 counts less
#guard DeGlobal.Y2026.Social.c3.ticks 101401 == DeGlobal.Y2026.Social.c3.ticks 101400 && DeGlobal.Y2026.Social.c3.ticks 202800 == DeGlobal.Y2026.Social.c3.ticks 101400
#guard decide (DeGlobal.Y2026.Social.c3.ticks 101399 < DeGlobal.Y2026.Social.c3.ticks 101400)
-- provenance: statute (law/svbezgrv_2026_20261211.txt, SvBezGrV 2026 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 101 400 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 auf 69 750 Euro festgesetzt" (AV: SGB III § 341 (4), Umlage: § 358 (2) take the RV ceiling), quoted): ceiling 101,400; earnings above 101,400 add nothing, 101,399 counts less
#guard DeGlobal.Y2026.Social.c4.ticks 101401 == DeGlobal.Y2026.Social.c4.ticks 101400 && DeGlobal.Y2026.Social.c4.ticks 202800 == DeGlobal.Y2026.Social.c4.ticks 101400
#guard decide (DeGlobal.Y2026.Social.c4.ticks 101399 < DeGlobal.Y2026.Social.c4.ticks 101400)
-- provenance: statute (law/svbezgrv_2026_20261211.txt, SvBezGrV 2026 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 101 400 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 auf 69 750 Euro festgesetzt" (KV: SGB V § 223 (3), PV: SGB XI § 55 (2) take the § 6 (7) limit), quoted): ceiling 69,750; earnings above 69,750 add nothing, 69,749 counts less
#guard DeGlobal.Y2026.Social.c1.ticks 69751 == DeGlobal.Y2026.Social.c1.ticks 69750 && DeGlobal.Y2026.Social.c1.ticks 139500 == DeGlobal.Y2026.Social.c1.ticks 69750
#guard decide (DeGlobal.Y2026.Social.c1.ticks 69749 < DeGlobal.Y2026.Social.c1.ticks 69750)
-- provenance: statute (law/svbezgrv_2026_20261211.txt, SvBezGrV 2026 § 4 (1) 1.: "in der allgemeinen Rentenversicherung auf 101 400 Euro jährlich" and § 3 (2): "Die Jahresarbeitsentgeltgrenze nach § 6 Absatz 7 des Fünften Buches Sozialgesetzbuch wird für das Jahr 2026 auf 69 750 Euro festgesetzt" (KV: SGB V § 223 (3), PV: SGB XI § 55 (2) take the § 6 (7) limit), quoted): ceiling 69,750; earnings above 69,750 add nothing, 69,749 counts less
#guard DeGlobal.Y2026.Social.c2.ticks 69751 == DeGlobal.Y2026.Social.c2.ticks 69750 && DeGlobal.Y2026.Social.c2.ticks 139500 == DeGlobal.Y2026.Social.c2.ticks 69750
#guard decide (DeGlobal.Y2026.Social.c2.ticks 69749 < DeGlobal.Y2026.Social.c2.ticks 69750)
-- B4 contribution ceiling statute tests: end
