import NlGlobal.Social
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-! # Netherlands 2026: employer contributions (2200/3000), rewritten from `NlGlobal.Social` (2025)

Belastingdienst, tabellen 2026 (RESEARCH_ERRATA nl 14, 15, research reviewer E, A; RESUME 9 builder 2):
* Zvw art. 42-43 werkgeversheffing 2026: 6,10 % (2025: 6,51 %), maximum bijdrage-inkomen € 79.409 (2025: € 75.864);
* Wfsv art. 27 AWf laag 2,74 % (unchanged), maximum premieloon € 79.409 (Wfsv art. 17 (1));
* Wfsv art. 36 (1) Aof hoog 7,63 % (2025: 7,64 %);
* Wet kinderopvang art. 1.10 (1) opslag 0,50 % (unchanged). Ufo0.68% is computed for explicitly declared covered public household employment, replacing AWf; Whk assessment-rate derivation is not modelled and supplied applicable Whk rates are computed as in2025. -/

namespace NlGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { NlGlobal.Social.c0 with sched := Schedule.flat 610, ceiling := 79409 }) ⟨"NlGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := Contribution.withContribId ( { NlGlobal.Social.c1 with ceiling := 79409 }) ⟨"NlGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := Contribution.withContribId ( { NlGlobal.Social.c2 with sched := Schedule.flat 763, ceiling := 79409 }) ⟨"NlGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { NlGlobal.Social.c3 with ceiling := 79409 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Zvw art. 42-43; 2026: 6,10 %, maximum bijdrage-inkomen € 79.409 (Belastingdienst tabellen 2026)"),
   (c1, .sscEmployer, "Wfsv art. 27 (1), (3), art. 17 (1); 2026: 2,74 %, maximum premieloon € 79.409 (Belastingdienst tabellen 2026)"),
   (c2, .sscEmployer, "Wfsv art. 36 (1); 2026: 7,63 % (Belastingdienst tabellen 2026)"),
   (c3, .sscEmployer, "Wet kinderopvang art. 1.10 (1); 2026: 0,50 % (Belastingdienst tabellen 2026)")]

/-- Stcrt. 2025, 42324 art. IV (2): "Het hoge premiepercentage, bedoeld in artikel 27, eerste lid, van de Wet
financiering sociale verzekeringen, is voor het jaar 2026 7,74%." (bp) -/
def awfHighBp : Int := 774

/-- Stcrt. 2025, 42324 art. VI (2): "Het lage premiepercentage, bedoeld in artikel 36, eerste lid, van de Wet
financiering sociale verzekeringen, is voor het jaar 2026 6,27%." (bp) -/
def aofLowBp : Int := 627

/-- National ordinary-employment profile, 2026. Wfsv arts. 27(1)-(3), 36(1)-(4);
Besluit Wfsv arts. 2.2-2.4a, 2.19d, January and later-2026 consolidations.
Stcrt. 2025, 42324 art. IV: "Het hoge premiepercentage ... voor het jaar 2026 7,74%";
art. VI: "Het lage premiepercentage ... voor het jaar 2026 6,27%";
art. III: "voor een loontijdvak van een jaar € 79.409".
https://zoek.officielebekendmakingen.nl/stcrt-2025-42324.html
https://wetten.overheid.nl/BWBR0017745/2026-01-01
https://wetten.overheid.nl/BWBR0019070/2026-01-01
Source versions, hashes, original quotations and conditions: owners/NL/LAW_SOURCES.json, FIXES.md.
The flags declare final AWf qualification (including documentation, period and
retrospective revision rules) and statutory Aof employer class (including prior
payroll, sector, transfer and start-up rules). All workers share these facts for
the full year. Benefits and social-work wages are outside this profile. Mixed or
changing classifications and Whk assessment-rate derivation are not computed; supplied applicable Whk rates are priced. Declared covered public household employment selects Ufo instead of AWf. Missing flags preserve
the existing low-AWf/high-Aof profile; no class is inferred from current payroll. -/
def classifiedContribs (g : CanonGlobal) : List (Contribution × Oecd × String) :=
  if g.year != 2026 then contribs else
  let awfLow := (g.raw.getObjValAs? Bool "nlAwfLowEligible").toOption.getD true
  let aofSmall := (g.raw.getObjValAs? Bool "nlAofSmallEmployer").toOption.getD false
  contribs.map fun (c, o, st) =>
    if c.isContrib c1 && !awfLow then
      ({ c1 with name := "Premie Algemeen Werkloosheidsfonds (hoog)", sched := Schedule.flat awfHighBp }, o,
       "Wfsv art.27; Besluit Wfsv arts.2.2-2.4a; Stcrt.2025,42324 arts.III/IV:2026 AWf high7.74%, annual ceiling79409; final qualification declared for all workers and the full year; mixed/partial-year profiles, Whk assessment-rate derivation and Ufo not computed; supplied applicable Whk rates are priced")
    else if c.isContrib c2 && aofSmall then
      ({ c2 with name := "Premie Arbeidsongeschiktheidsfonds (laag)", sched := Schedule.flat aofLowBp }, o,
       "Wfsv art.36; Besluit Wfsv art.2.19d; Stcrt.2025,42324 arts.III/VI:2026 Aof low6.27%, annual ceiling79409; statutory small-employer class declared for all ordinary employees and the full year; benefit/social-work wages, mixed/partial-year profiles, Whk assessment-rate derivation and Ufo not computed; supplied applicable Whk rates are priced")
    else (c, o, st)

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if NlGlobal.Social.controllingDirector g i then [] else
    (NlGlobal.Social.fullYearEmployeeInsuranceContribs g a.age (NlGlobal.Social.publicEmploymentContribs g i (classifiedContribs g))).map fun (c, o, st) =>
      { charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st) (chargeId := NlGlobal.Social.contribChargeId c) with adult := some i }

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  (classifiedContribs g).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st) (chargeId := NlGlobal.Social.contribChargeId c)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some NlGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ NlGlobal.Social.whkCharges c1.ceiling g }]

-- 50 000: 6,10 % = 3 050 (2025: 6,51 % = 3 255); 200 000: 6,10 % x 79 409 = 4 843,95, rounded down as the 2025 family (2025: 4 938)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 3050 && NlGlobal.Social.c0.amount 50000 == 3255
#guard c0.amount 200000 == 4843 && NlGlobal.Social.c0.amount 200000 == 4938
-- 77 000: between the two maxima (capped at 75 864 in 2025, not in 2026): AWf 2,74 % x 77 000 = 2 109,80 -> 2 109
#guard c1.amount 77000 == 2109 && NlGlobal.Social.c1.amount 77000 == 2078
#guard c2.amount 100000 == 6058 && NlGlobal.Social.c2.amount 100000 == 5796
#guard c3.amount 50000 == NlGlobal.Social.c3.amount 50000

end NlGlobal.Y2026.Social
