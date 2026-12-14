import DkGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import DkGlobal.FamilyIds
import DkGlobal.ChargeIds

/-!
Denmark, national employer ATP A-rate,2022-2026. 
Official identities/operative Danish words/year and conditions:
global/household/nc1/DK_EMPLOYER/law_manifest.json and LAW.md.
Held BEK1385/2015§2(1)/(6)/(7),§3(1),§17,annex1:
https://www.retsinformation.dk/eli/lta/2015/1385/xml
SHA bc4172b207e3e1f6199002eb219be75c0d3d9e826ba18c77ca85eaa49239e777.
"Det almindelige årsbidrag ...udgør3.408 kr.";§17 effective1Jan2016.
Monthly employer table ("Arbejdsgivers ...Andel (2/3)"):
"Mindst117 ...189,35"; "Mindst78 ...126,25"; "Mindst39 ...63,10";
"Under39 ...0,00". These rounded table amounts, not fractions of the
unrounded annual share, apply to declared monthly periods in2022/2023.
BEK1473/2021 amends only unknown-hours conversion and collection costs,
effective1July2021; those rules are not computed here. SHA
a2530c79c121d3cd073bbe9f51f8fa8ea70f62410260bd6fe24d84c10ea99d8d.
Fresh BEK1621/2023§§2-5/13,annex1, effective1Jan2024, repeals1385 then:
https://www.retsinformation.dk/eli/lta/2023/1621/xml
SHA7c2a69847096909f55e6e5eca19caf3f010901693ad795ccf503171f9a41ff39.
"Det almindelige årsbidrag udgør3.564 kr. (A-satsen)"; employer monthly
"Mindst117 ...198"; "Mindst78 ...132"; "Mindst39 ...66"; "Under39 ...0".
Section3: "samlede antal timer i den enkelte lønperiode"; §4/5 includes
credited absences and accrual/rotation rules. Input hours must already be
the final legally assessed hours, equal for all twelve months.
No unknown-hour wage conversion, overtime/rotation or absences are derived.
Fresh official ATP-authored borger.dk "ATP-satser for2026 i privat
virksomhed" separately publishes2026 A employer198/132/66/0 and the same
117/78/39 monthly cutoffs; exact URL/hash is in the manifest and below.
Fresh LBK976/2026§15(6): "Arbejdsgiveren betaler2/3 af bidraget og
medlemmet1/3"; §§2/3 cover membership/foreign arrangements, delegated
and declared rather than inferred. Its short XMLmetadata EndDate is not
an enacted repeal clause. The2026 authority table, not a date inference
from metadata, supports the2026 amount. No current B-F rate is inferred.

The global ROOT request dkAtpCoveredAnnualMonthly=true declares one
ordinary covered private employee/employment/employer, twelve full calendar
months with unchanged coverage/status, and final constant legally assessed
monthly hours. Existing ROOT dkAtpMonthlyHoursKnown=true and integer
dkAtpMonthlyHours>=0 are required; ROOT dkAtpRateClass="A" is explicit.
The root declaration is for a household with one adult aged 18+. In 2025/26
each worker in a two-adult household can instead supply all four fields on
their own adult record. A root declaration is never shared by both workers.
For 2025/26, confirmed employment and
assessed hours govern both shares regardless of the form of remuneration or
separate own-account income. The historical employer-only profile still
requires positive wages and no pension or self-employment income.
Companies, foreign exceptions, partial years, irregular pay periods/hours,
other employment and non-A classifications are outside this scope. Missing
or contradictory facts leave the modern subtotal unchanged plus grade C;
historical ATP remains grade C with no amount. No facts inserted in tests.

Monthly amounts in hundredths are summed then converted to existing global
whole DKK by rounding down; this is the output interface convention, not
a new annual statutory rounding rule. ATP only; AUB/AES/Barsel.dk/financing
and other employer costs/other historical tax families remain unmodelled.
An aggregate employer-total gradeC notice prevents treating ATP as a known
complete2200 total. Modern no-request outputs and all legacy outputs are
unchanged; both2025 and2026 use independently read year evidence.
-/
-- https://www.borger.dk/pension-og-efterloen/atp-livslang-pension-oversigt/atp-bidraget/atp-satser-for-privat-virksomhed
namespace DkGlobal.AtpMonthly
open TaxKernel TaxKernel.Global

def flag (g : CanonGlobal) (k : String) : Bool :=
  (g.raw.getObjValAs? Bool k).toOption.getD false

def requested (g : CanonGlobal) : Bool := flag g TaxKernel.K.«dkAtpCoveredAnnualMonthly».name

private def placementNotes (g : CanonGlobal) : List String := Id.run do
  let nested := g.raw.getObjValD TaxKernel.K.«household».name
  if !(requested g || (nested.getObjValAs? Bool "dkAtpCoveredAnnualMonthly").toOption.getD false) then return []
  -- BEK 1621/2023 § 3, bilag 1: use the declared covered employment's hours, not a household-level substitute.
  let keys := ["dkAtpCoveredAnnualMonthly", "dkAtpMonthlyHoursKnown", "dkAtpMonthlyHours", "dkAtpRateClass"]
  let misplaced := keys.filter fun key => match (nested.getObjVal? key).toOption with
    | none => false
    | some value => (g.raw.getObjVal? key).toOption != some value
  if misplaced.isEmpty then return []
  return [s!"ATP annual monthly coverage: ignored household fields {String.intercalate ", " misplaced}; supply these declarations at the top level. Only top-level values are used."]

private def outsideTerms (record : Lean.Json) : Bool :=
  ["dkAtpForeignException", "dkAtpPartialYear", "dkAtpVariableHours",
   "dkAtpWeeklyOrCasual", "dkAtpOtherEmployment"].any (boolField record)

private def coveredHours (record : Lean.Json) : Option Int := do
  guard (TaxKernel.K.«dkAtpCoveredAnnualMonthly».bool record && TaxKernel.K.«dkAtpMonthlyHoursKnown».bool record &&
    (record.getObjValAs? String "dkAtpRateClass").toOption == some "A" && !outsideTerms record)
  let hours ← (record.getObjValAs? Int "dkAtpMonthlyHours").toOption
  guard (hours >= 0)
  return hours

def outsideAnnualProfile (g : CanonGlobal) : Bool :=
  g.entity == .company || g.household.adults.length != 1 || (coveredHours g.raw).isNone ||
  g.household.adults.any (fun adult => adult.age < 18)

private def modernWorkers (global : CanonGlobal) : List (Nat × Int) :=
  if global.entity == .company || outsideTerms global.raw then [] else
  let paired := global.household.adults.length == 2
  global.household.adults.zipIdx.filterMap fun (adult, index) => do
    guard (adult.age >= 18)
    -- BEK 1621/2023 § 3(1), bilag 1: use the assessed hours of this employee, not another adult's hours.
    let record ← if paired then (TaxKernel.K.«adults».arr global.household.raw)[index]? else some global.raw
    let hours ← coveredHours record
    return (index, hours)

def outside (g : CanonGlobal) : Bool :=
  outsideAnnualProfile g || g.household.adults.any (fun adult =>
    adult.wages <= 0 || adult.selfEmployment != 0 || adult.pension != 0)

def monthlyCents (y : Nat) (hours : Int) : Int :=
  if hours < 39 then 0 -- both ordinancesannex1:"Under39 ...0,00"; ATP2026 table too.
  else if hours < 78 then
    if y <= 2023 then 6310 else 6600 -- 2022/23:"63,10";2024/25:"66";2026:"66,00".
  else if hours < 117 then
    if y <= 2023 then 12625 else 13200 -- 2022/23:"126,25";2024/25:"132";2026:"132,00".
  else if y <= 2023 then 18935 else 19800 -- 2022/23:"189,35";2024/25:"198";2026:"198,00".

private def annualAmount (year : Nat) (hours : Int) : Int :=
  divR .down (12 * monthlyCents year hours) 100

def amount (y : Nat) (g : CanonGlobal) : Int :=
  annualAmount y ((g.raw.getObjValAs? Int "dkAtpMonthlyHours").toOption.getD 0)

def statute (y : Nat) : String :=
  s!"Employer ATP A-rate;{y};BEK1385/2015§§2-5/17,annex1 for2022/2023;BEK1621/2023§§2-5/13,annex1 from2024;ATP official2026 monthly table;declared covered private employee/one full-year employer/twelve equal assessed monthlyhours;monthly table amounts summed then whole-DKK interface conversion"

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outside g then [] else
  (g.household.adults.filter (fun a => a.wages > 0)).map fun a =>
    -- D21: the typed adult index matches the label "adult 1" this rule prints
    { charge .sscEmployer "ATP-bidrag (arbejdsgiverandel)" a.wages id
      (fun _ => amount y g) (event := "adult 1") (level := .social)
      (bearer := .employer) (statute := statute y) (chargeId := some DkGlobal.ChargeIds.AtpBidragArbejdsgiverandel) with adult := some 0 }

def missing : String :=
  "2200 employer ATP: confirmed private A-rate/full-calendar coverage/final monthly-hours facts missing or outside profile (grade C); modern existing subtotal retained"

def remainder : String :=
  "2200 employer total: only ATP component represented; AUB,AES,Barsel.dk,finansieringsbidrag and other employer amounts not modelled (grade C)"

/-- ATP-loven §§ 2, 15(6); BEK 1621/2023 § 3, bilag 1: for private A in
2025/26 the employee pays half the employer share in every monthly band. -/
def routeAnnualShares (year : Nat) (global : CanonGlobal) (household : HouseholdLine) : HouseholdLine :=
  let workers := modernWorkers global
  if workers.isEmpty then household else
  let adults := (TaxKernel.K.«adults».arr household.raw).toList.zipIdx.map fun (adult, index) =>
    match workers.find? (fun worker => worker.1 == index) with
    | none => adult
    | some (_, hours) =>
      let employer := annualAmount year hours
      (adult.setObjVal! TaxKernel.K.«atpOwn».name (Lean.toJson (employer / 2))).setObjVal! TaxKernel.K.«atpEmployer».name (Lean.toJson employer)
  { household with raw := household.raw.setObjVal! TaxKernel.K.«adults».name (Lean.Json.arr adults.toArray) }

def family (y : Nat) : Family :=
  { name := "2200/3000 employer contributions", id := some DkGlobal.FamilyIds.fam22003000EmployerContributions, covers := [.sscEmployer],
    run := fun _ g _ => charges y g }

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => (if outside g then [missing] else []) ++ [remainder],
    notes := [s!"{y}: primary monthly employer ATP A-table read; other historical tax families/PIT and employer components unread"] }

def modern (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  let y := if m.year == 2025 then 2025 else 2026
  { m with
    route := fun global => routeAnnualShares y global (m.route global),
    families := m.families.map (fun f =>
      if f.id != some DkGlobal.FamilyIds.fam22003000EmployerContributions then f else
      { f with run := fun args g prev =>
          let old := f.run args g prev
          let entries := (modernWorkers g).map fun (index, hours) =>
            { charge .sscEmployer "ATP-bidrag (arbejdsgiverandel)" hours id (fun _ => annualAmount y hours)
              (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := statute y) (chargeId := some DkGlobal.ChargeIds.AtpBidragArbejdsgiverandel) with adult := some index }
          old.filter (fun item => !entries.any (fun entry => item.isId DkGlobal.ChargeIds.AtpBidragArbejdsgiverandel && entry.adult.isSome && entry.adult == item.adult)) ++ entries }),
    unsupported := fun args g => m.unsupported args g ++ placementNotes g ++
      (let declared := (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.filter fun (adult, _) =>
         g.household.adults.length == 2 && TaxKernel.K.«dkAtpCoveredAnnualMonthly».bool adult
       if !requested g && declared.isEmpty then [] else
       let workers := modernWorkers g
       let incomplete := (requested g && (workers.isEmpty || workers.length != g.household.adults.length)) ||
         declared.any (fun (_, index) => !workers.any (fun worker => worker.1 == index))
       (if incomplete then [missing] else []) ++ [remainder]) }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022,2023,2024].map fun y => DkGlobal.model.forYear (plan y)) }
end DkGlobal.AtpMonthly
