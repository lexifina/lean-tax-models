import NlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-!
# NL 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/NLTax/Params.lean`, vendored, sha256 in VENDORED.sha256) (Belastingdienst rate table for 2025, an official secondary source).
* NLTax.Params: "Zvw inkomensafhankelijke bijdrage 2025: 5,26 % (aanslag / inhouding), werkgeversheffing 6,51 %, maximum" `zvwMax` = € 75.864


FT review (2026-11-21): **Regeling van de Minister van SZW van 19 november 2024** (Stcrt. 2024, 38722; in force
1 January 2025; `nl/law/stcrt-2024-38722.html`): Artikel III "Het bedrag, bedoeld in artikel 17, eerste lid ... van de
Wet financiering sociale verzekeringen, bedraagt voor het jaar 2025 ... € 75.864"; Artikel IV "Het lage
premiepercentage, bedoeld in artikel 27 ... is voor het jaar 2025 2,74%. Het hoge premiepercentage ... 7,74%";
Artikel VI "Het hoge premiepercentage, bedoeld in artikel 36, eerste lid ... 7,64%. Het lage premiepercentage ...
6,28%"; Artikel VII "De premieopslag, bedoeld in artikel 1.10, eerste lid, van de Wet kinderopvang, is voor het jaar
2025 0,50%" ("een opslag op de premie voor het Aof", toelichting). The household's employee is taken on a written
permanent contract (AWf low rate, Wfsv art. 27 (3)) and its employer as not small (Aof high rate, art. 36 (1)); the
Whk assessment-rate derivation is not modelled; supplied applicable Whk rates are priced. Declared covered public household employment selects Ufo instead of AWf below.
-/

namespace NlGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "Werkgeversheffing Zvw", sched := Schedule.flat 651, ceiling := 75864 }) ⟨"NlGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

/-- Wfsv art. 27 AWf, low rate (written permanent contract), 2025: 2,74 % (Stcrt. 2024, 38722 art. IV); maximum
premieloon € 75.864 (art. III, Wfsv art. 17 (1)). -/
def c1 : Contribution := Contribution.withContribId ( { name := "Premie Algemeen Werkloosheidsfonds (laag)", sched := Schedule.flat 274, ceiling := 75864 }) ⟨"NlGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
/-- Wfsv art. 36 (1) Aof, high rate, 2025: 7,64 % (art. VI). -/
def c2 : Contribution := Contribution.withContribId ( { name := "Premie Arbeidsongeschiktheidsfonds (hoog)", sched := Schedule.flat 764, ceiling := 75864 }) ⟨"NlGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
/-- Wet kinderopvang art. 1.10 (1): opslag on the Aof premium, 2025: 0,50 % (art. VII). -/
def c3 : Contribution := Contribution.withContribId ( { name := "Opslag kinderopvangtoeslag (Aof)", sched := Schedule.flat 50, ceiling := 75864 }) ⟨"NlGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Zvw art. 42-43; 2025: 6,51 %, maximum bijdrage-inkomen € 75.864"),
   (c1, .sscEmployer, "Wfsv art. 27 (1), (3); Stcrt. 2024, 38722 art. IV (2,74 %), art. III (max € 75.864)"),
   (c2, .sscEmployer, "Wfsv art. 36 (1); Stcrt. 2024, 38722 art. VI (7,64 %), art. III"),
   (c3, .sscEmployer, "Wet kinderopvang art. 1.10 (1); Stcrt. 2024, 38722 art. VII (0,50 %), art. III")]

/-- L057 (reviewer D18): the typed id of the charge a contribution makes: its contribution id (`none` when it has none).
A variant (`{ c1 with name := "… (hoog)" }`) keeps its contribution's id; within one run of the family the
classification flags are the same for every worker, so one id names one printed premium per event. Never printed. -/
def contribChargeId (c : Contribution) : Option ChargeId := c.id.map fun i => ⟨i.name⟩

/-- L057 (reviewer D18): the typed id of the Whk premium charge. -/
def whkChargeId : ChargeId := ⟨"NlGlobal.Social.whk"⟩

/-- Wfsv27(1)-(3),36(1)-(4); BesluitWfsv2.2-2.4,2.19d;
Stcrt2024,38722 arts.III/IV/VI (2025 ceiling75864; AWf2.74/7.74%, Aof6.28/7.64%).
https://wetten.overheid.nl/jci1.3:c:BWBR0017745&artikel=27&g=2025-07-01
https://wetten.overheid.nl/jci1.3:c:BWBR0019070&g=2025-07-01
https://zoek.officielebekendmakingen.nl/stcrt-2024-38722.html
nlAwfLowEligible declares the final low-rate qualification, including written
non-call permanent/qualifying training/young-worker cases and retrospective
revision rules. nlAofSmallEmployer declares the statutory classification using
second-prior-year payroll, with transfer/start-up rules. Neither is inferred
from current headcount or current wages. Ordinary employee wages only; benefits
and social-work wages requiring Aof high rate are outside this input profile.
Absent facts preserve the existing low-AWf/high-Aof headline. -/
def classifiedContribs2025 (g : CanonGlobal) : List (Contribution × Oecd × String) :=
  if g.year != 2025 then contribs else
  let awfLow := (g.raw.getObjValAs? Bool "nlAwfLowEligible").toOption.getD true
  let aofSmall := (g.raw.getObjValAs? Bool "nlAofSmallEmployer").toOption.getD false
  contribs.map fun (c, o, st) =>
    if c.isContrib c1 && !awfLow then
      ({ c1 with name := "Premie Algemeen Werkloosheidsfonds (hoog)", sched := Schedule.flat 774 }, o,
       "Wfsv27; BesluitWfsv2.2-2.4; Stcrt2024,38722 arts.III/IV:2025 high AWf7.74%, annual ceiling75864; final eligibility declared")
    else if c.isContrib c2 && aofSmall then
      ({ c2 with name := "Premie Arbeidsongeschiktheidsfonds (laag)", sched := Schedule.flat 628 }, o,
       "Wfsv36; BesluitWfsv2.19d; Stcrt2024,38722 arts.III/VI:2025 small-employer Aof6.28%, annual ceiling75864; statutory class declared")
    else (c, o, st)

/-- Ufo premium record, lifted from `publicEmploymentContribs` (outputs unchanged). Stcrt. 2025, 42324 art. V:
"is voor het jaar 2026 0,68%"; art. III maximum premieloon "€ 79.409" (2026); Stcrt. 2024, 38722 art. V/III: 0,68 %,
"€ 75.864" (2025). -/
@[simp] def ufoContrib (year : Nat) : Contribution :=
  Contribution.withContribId { name := "Premie Uitvoeringsfonds voor de overheid (Ufo)", sched := Schedule.flat 68, ceiling := (if year == 2026 then 79409 else 75864) } ⟨"NlGlobal.Social.ufo"⟩

/-- Wfsv1(p,r),24(1),29-31; national Netherlands, 2025 and 2026.
Art.24(1): "Deze afdeling is niet van toepassing op overheidswerkgevers
voorzover zij werkgever zijn van overheidswerknemers". Art.24(2) benefit
exceptions remain outside this declared ordinary current-employment profile.
Art.30: "De premie is verschuldigd door de overheidswerkgever".
Stcrt2024,38722 art.V (2025) and Stcrt2025,42324 art.V (2026):
"voor het jaar 2025 0,68%" / "voor het jaar 2026 0,68%".
Article III: annual maximum "€ 75.864" / "€ 79.409"; both art.IX start
on 1 January of the named year. Dated official URLs, complete page hashes and
original operative text: ownnl/public_ufo_law.json.
The adult flag nlUfoCoveredPublicEmployment declares legally classified public
employer AND public employee, full-year same-employer current remuneration,
ordinary insurance coverage before AOW, and no art.24(2) benefit exceptions.
Sector/entity names do not establish that classification. Existing Aof class,
Zvw and assessed Whk inputs remain applicable; changing/mixed periods and
public-company payroll aggregation are outside this household input. -/
def publicEmploymentContribs (g : CanonGlobal) (i : Nat)
    (xs : List (Contribution × Oecd × String)) : List (Contribution × Oecd × String) :=
  let aj := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null
  if (g.year != 2025 && g.year != 2026) ||
      (aj.getObjValAs? Bool "nlUfoCoveredPublicEmployment").toOption != some true then xs else
  let ufo : Contribution := ufoContrib g.year
  xs.map fun (c, o, st) =>
    -- L057 (reviewer D13): the high-rate AWf premium is `{ c1 with name := "… (hoog)" }` (classifiedContribs, 2025 and 2026),
    -- so it carries c1's id: `isContrib c1` picks the low and the high rate, as the two name tests did
    if c.isContrib c1 then
      (ufo, o, "Wfsv1(p,r),24(1)-(2),29-31: declared full-year covered public current employment; Ufo replaces AWf; Stcrt2024,38722V/III for2025 and Stcrt2025,42324V/III for2026:0.68%, annual same-employer ceiling75864/79409")
    else (c, o, st)

/-- Wfsv art.21, national Netherlands, 2025-01-01 and 2026-01-01:
"Geen premies voor de werknemersverzekeringen zijn verschuldigd met ingang van
 de eerste dag van de maand waarin de verzekerde de pensioengerechtigde leeftijd
 ... zal bereiken".
https://wetten.overheid.nl/BWBR0017745/2025-01-01
ownnl/age_rule_wfsv_2025-01-01.html SHA256 59b4fa26ce46d43ba855e8a3a14124fb1a1caf2013a4aa0fce7b7c4dd54aec6c
https://wetten.overheid.nl/BWBR0017745/2026-01-01
owners/NL/wfsv-2026.html SHA256 b15ee46d10d89fe71da0793f7be60f7503841c79dcf62deed73cb9e173154c99
AOW art.7a(1)(m),(n), 2025 version: "in 2024: 67 jaar"; "in 2025: 67 jaar".
"Op pensioengerechtigden die in een bepaald kalenderjaar de pensioengerechtigde
leeftijd hebben bereikt zijn ... in de kalenderjaren daarna niet van toepassing."
https://wetten.overheid.nl/BWBR0002221/2025-01-01
ownnl/age_rule_aow_2025-01-01.html SHA256 3a3b984c04927129cde8410fb904204ccda07dda0acbbd56054a2fbb0e3286b2
Annual age 68 or greater establishes prior-year retirement age in both keys.
The age-67 transition needs a birth month; partial-year premiums are not computed.
Zvw is separate. Wet kinderopvang art.1.10(1), both years:
"het heffen van een opslag op de premie, bedoeld in artikel 36 van de Wet
financiering sociale verzekeringen". No Aof premium means no surcharge.
2025 official article link (version 2024-12-11, requested valid 2025-01-01):
https://wetten.overheid.nl/jci1.3:c:BWBR0017017&artikel=1.10&g=2025-01-01
ownnl/age_rule_wk_2025_article110.html SHA256 bfeeae33b2c7293e0a37f27e39f1f9d60558cbcc86a452386c863aee005e9116
2026 https://wetten.overheid.nl/BWBR0017017/2026-01-01
ownnl/age_rule_wk_2026.html SHA256 51e72174c40d32d0e476d499283881d1138c2cc2f5f7731f18ed2018df3e3241 -/
def fullYearEmployeeInsuranceContribs (g : CanonGlobal) (age : Nat)
    (xs : List (Contribution × Oecd × String)) : List (Contribution × Oecd × String) :=
  if (g.year == 2025 || g.year == 2026) && age > 67 then
    xs.filter fun (c, _, _) => c.isContrib c0
  else xs

/-- Wfsv16(1): "het loon en de gage overeenkomstig de Wet op de loonbelasting";
17(1): "bij dezelfde werkgever tot geen hoger bedrag";38(3): "Elk jaar wordt
met ingang van 1 januari een opslag of korting vastgesteld". Both2025/2026
originals, dated official URLs and full SHA256: ownnl/X4dc_Whk_law.json.
`nlWhkRateBp` supplies the applicable assessed combined rate for the represented
insured wage class after self-insurance and other contribution exceptions.
The rate is not inferred from employer size. Annual ordinary wages, including
recognised taxable current-employment benefits, share the existing annual cap.
Company payroll retains the existing uniform-wage, single-employer profile. -/
def whkAt (ceiling : Int) (rateJ : Lean.Json) (wages units : Int)
    (event : String) (bearer : Bearer) : List Charge :=
  match rateJ with
  | .num n =>
    let rate := numToInt n
    if rate < 0 || wages <= 0 then [] else
    let c : Contribution := { name := "Premie Werkhervattingskas (Whk)", sched := Schedule.flat rate, ceiling := ceiling }
    [charge .sscEmployer c.name wages id (fun x => units * c.amount (x / units))
      (event := event) (level := .social) (bearer := bearer) (chargeId := some whkChargeId)
      (statute := "Wfsv16(1),17(1),38: applicable assessed Whk rate supplied in nlWhkRateBp; current-employment wages including taxable benefits, annual same-employer ceiling; full-year ordinary insured profile")]
  | _ => []

def whkCharges (ceiling : Int) (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  if g.entity == .company then
    let n : Int := max 1 (g.company.employees : Int)
    whkAt ceiling ((g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«nlWhkRateBp».name)
      g.company.payroll n "payroll" .entity
  else
    g.household.adults.zipIdx.flatMap fun (a, i) =>
      let aj := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null
      if NLTax.DirectorProfile.eligible g.year g.household.raw aj then [] else
      (whkAt ceiling (aj.getObjValD TaxKernel.K.«nlWhkRateBp».name) a.wages 1 s!"adult {i + 1}" .employer).map
        fun c => { c with adult := some i }

/-- Handboek2025 18.1.1 /2026 18.1.6, Zvw43(2)(a): the declared
controlling director is outside employee insurance and bears personal Zvw.
Ownnlb/X87b9e997_law.json records original words, dates and hashes. -/
def controllingDirector (g : CanonGlobal) (i : Nat) : Bool :=
  NLTax.DirectorProfile.eligible g.year g.household.raw
    ((TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null)

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if controllingDirector g i then [] else
    (fullYearEmployeeInsuranceContribs g a.age (publicEmploymentContribs g i (classifiedContribs2025 g))).map fun (c, o, st) =>
      { charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st) (chargeId := contribChargeId c) with adult := some i }

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  (classifiedContribs2025 g).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st) (chargeId := contribChargeId c)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", id := some NlGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ whkCharges c1.ceiling g }]

def absent : List Absent :=
  []

def notes : List String := ["NL 2200/3000: 2025 (Belastingdienst table via the 1.x model)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 &&
      ((g.raw.getObjValAs? Bool "nlAwfLowEligible").toOption.getD true == false ||
       (g.raw.getObjValAs? Bool "nlAofSmallEmployer").toOption.getD false) then
    ["2025 ordinary employment: final AWf low-rate qualification and statutory Aof small-employer class are explicit. All included workers share these facts. Eligibility includes retrospective AWf revision and Aof prior-year/transfer/start-up rules; excluded benefit/social-work payments need their own profile. Whk assessment-rate derivation and Ufo remain outside these charges; supplied applicable Whk rates are computed; company wages are spread evenly with per-worker annual ceilings."]
  else
    (if g.entity == .household then ["werknemersverzekeringen: AWf at the low rate (written permanent contract), Aof at the high rate (employer not small); Whk assessment-rate derivation and Ufo not modelled; supplied applicable Whk rates are computed"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 3255
#guard c0.amount 200000 == 4938
-- Stcrt. 2024, 38722 arts. III, IV, VI, VII
#guard c1.amount 100000 == 2078
#guard c2.amount 100000 == 5796
#guard c3.amount 100000 == 379
#guard c1.amount 50000 == 1370

end NlGlobal.Social
