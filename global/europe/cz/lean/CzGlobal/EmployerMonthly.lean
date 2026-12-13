import CzGlobal.Model
import TaxKernel.Global2
import CzGlobal.FamilyIds

/-!
Czechia, national employer social security: explicit uniform monthly profile,
2025 and 2026. Official source hashes, operative Czech words,
year versions and conditions: global/household/nc1/CZ_EMPLOYER/law_manifest.json
and LAW.md. Act589/1992, official e-Sbirka versions2025-01-01,2025-07-01,
2026-01-01 and2026-11-01 (the last returned for the2026-12-31 request):
https://www.e-sbirka.cz/sb/1992/589/2025-01-01
SHA e66470c5662811d6702dfda16fb9a96722ce87bc340aae3ec9b55515484cabe3.
Section6(1): "Rozhodným obdobím ... je kalendářní měsíc".
Section7(1)(a): "u zaměstnavatele 24,8 % ... § 5a odst. 1 písm. a)";
section7(3): "Pojistné se zaokrouhluje na celé koruny směrem nahoru".
Section7a(1)(a): "dosáhl alespoň 55 let";7a(2): "kratší ... než ...
stanovená týdenní ... nejméně 8 hodin a nejvíce 30 hodin týdně".
Section7a(3)(a)/(b): "vyšší než 1,5násobek průměrné mzdy" / "vyšší
než 1,15 % průměrné mzdy"; both limits and hourly base round upward.
Section7a(3)(c): "překročí ... 138 hodin"; paid leave counts as hours.
Section7b(1): "za kalendářní měsíc činí 5 % z úhrnu vyměřovacích
základů ... Sleva ... zaokrouhluje ... směrem nahoru".
Sections7a(4)/(5),7b(4),7c: one employer, first/timely CSSZ notification,
conditions throughout each month, actual full timely claim using the legally
applicable filing. The2026 consolidated7c(1) changes filing to the unified
monthly report; the flag declares the legally applicable procedure satisfied,
including transitional arrangements, rather than modelling filing procedure.
Section15a(1)/(2)(a)/(4): annual48-times average ceiling; excess excluded
for this sole year employer. Section23b(4): average is the pension general
assessment base times coefficient, rounded upward. Official2025 NV282/2024
sections1/6: "za rok2023 činí43 682 Kč", "činí1,0658", effective1Jan2025,
SHA7607cbcc3aac1f6d7f18067ec93063e38036e5e31b288cadaacf38eee508e6bc:
https://www.e-sbirka.cz/sb/2024/282/2025-01-01
2025 average46557 = ceil(43682*1.0658); 2026 CSSZ annual publication:
"Průměrná mzda (tj.46 278 Kč ×1,0581)48 967 Kč"; SHA
f65d569dded4a6fd4c1954afd3ae448769abb97529589f8e5690b022beb04ccf;
the exact official CSSZ URL is below and in the manifest.

Request czEmployerMonthlyOrdinary=true. Three positive profile declarations
assert final ordinary insured cash base with no special/exempt status,
one private employment/one employer/one employee, and twelve full calendar
months with constant monthly base, hours, status and age category. Wages must
divide by12. Only a single adult aged21-64; no self-employment or pension.
The claim mode is explicit "none" or "full". The full mode requires known
shorter contractual time, weekly hours, worked monthly hours (including paid
leave), first/timely notification, full timely claim and partial-work-support
status. Other qualifying categories, partial claims/months, multiple workers,
risk/rescue/fire work, exempt remuneration, disability/sheltered work, foreign
insurance and changing profiles are outside scope. Missing/contrary facts
keep the existing subtotal and append grade C; they never receive a reduction.
Only the employer SOCIAL-security charge is replaced; health/PIT/other
families and the legacy interface retain the existing result. Annual health
premium settlement and OECD employer attribution conventions are unmodelled.
No request means byte-identical output, for both2025/2026 and other year keys.
-/
-- https://www.cssz.gov.cz/web/cz/uvod/-/asset_publisher/GQ48v1KeNe0J/content/id/3203431
namespace CzGlobal.EmployerMonthly
open TaxKernel TaxKernel.Global

def average (y : Nat) : Int :=
  if y == 2025 then 46557 -- §23b(4), NV282/2024§1: ceil(43682*1.0658),2025.
  else 48967 -- CSSZ2026: "Průměrná mzda ...48 967 Kč"; only2026 plan.

def requested (g : CanonGlobal) : Bool :=
  (g.household.bool? "czEmployerMonthlyOrdinary").getD false

def required : List String :=
  ["czEmployerFinalOrdinaryMonthlyBase", "czEmployerSoleEmploymentAndEmployee",
   "czEmployerFullCalendarConstantProfile"]

def excluded : List String :=
  ["czEmployerRiskRescueFire", "czEmployerForeignInsurance", "czEmployerExemptEmployment",
   "czEmployerDisabilitySheltered", "czEmployerOtherPensionBase", "czEmployerPartialYear",
   "czEmployerIrregularRemuneration", "czEmployerMultipleEmployment"]

def outside (g : CanonGlobal) : Bool :=
  g.entity == .company || g.household.adults.length != 1 ||
  required.any (fun k => !(g.household.bool? k).getD false) ||
  excluded.any (fun k => (g.household.bool? k).getD false) ||
  g.household.adults.any (fun a => a.wages < 0 || a.wages % 12 != 0 ||
    a.selfEmployment != 0 || a.pension != 0 || a.age < 21 || a.age >= 65) ||
  (match g.household.str? "czEmployerClaimMode" with
   | some "none" => false
   | some "full" =>
     ["czEmployerShorterThanStatutory", "czEmployerNotificationTimelyAndFirst",
      "czEmployerFullClaimTimely", "czEmployerPartialWorkSupport"].any
       (fun k => (g.household.bool? k).isNone) ||
     ["czEmployerContractedWeeklyHours", "czEmployerWorkedMonthlyHours"].any
       (fun k => (g.household.int? k).isNone) ||
     (g.household.int? "czEmployerContractedWeeklyHours").getD 0 < 0 ||
     (g.household.int? "czEmployerWorkedMonthlyHours").getD 0 <= 0
   | _ => true)

def eligible (y : Nat) (g : CanonGlobal) (m : Int) : Bool :=
  (g.household.str? "czEmployerClaimMode").getD "" == "full" &&
  g.household.adults.all (fun a => a.age >= 55) && -- §7a(1)(a): "alespoň55 let", throughout profile.
  (g.household.bool? "czEmployerShorterThanStatutory").getD false &&
  (g.household.bool? "czEmployerNotificationTimelyAndFirst").getD false &&
  (g.household.bool? "czEmployerFullClaimTimely").getD false &&
  !(g.household.bool? "czEmployerPartialWorkSupport").getD true &&
  let weekly := (g.household.int? "czEmployerContractedWeeklyHours").getD 0
  let hours := (g.household.int? "czEmployerWorkedMonthlyHours").getD 0
  weekly >= 8 && weekly <= 30 && -- §7a(2): "nejméně8 ...nejvíce30 hodin týdně".
  hours > 0 && hours <= 138 && -- §7a(3)(c): "překročí ...138 hodin".
  m <= ceilDiv (15 * average y) 10 && -- §7a(3)(a):1.5×average, ceil CZK.
  ceilDiv m hours <= ceilDiv (115 * average y) 10000 -- §7a(3)(b):1.15%average; both ceil CZK.

/-- Twelve separate monthly rounded premiums, with the sole payer's annual cap. -/
def monthlyGross (y : Nat) (m : Int) : Int :=
  (List.range 12).foldl (fun acc i =>
    acc + ceilDiv (2480 * min m (pos (48 * average y - (Int.ofNat i) * m))) 10000) 0
  -- §6(1),7(1)(a)/(3),15a(1)/(2)(a)/(4);48-times annual ceiling.

def replace (y : Nat) (g : CanonGlobal) (c : Charge) : Charge :=
  if !c.isId CzGlobal.ChargeIds.ErSocialSecurity then c else
  let w := g.household.adults.foldl (fun n a => n + a.wages) 0
  let m := w / 12
  let cr := if eligible y g m then 12 * ceilDiv (5 * m) 100 else 0 -- §7b(1):5%, monthly ceil.
  charge .sscEmployer c.tax w (fun x => min x (48 * average y))
    (fun _ => monthlyGross y m) (credit := cr) (event := c.event)
    (level := c.level) (bearer := .employer) (chargeId := c.chargeId)
    (statute := s!"zákon589/1992 Sb. §§5a(1)(a),6(1),7(1)(a)/(3),7a-7c,15a,23b(4); {y}; declared sole ordinary employee/employment, twelve constant full months, explicit claim mode and actual applicable notification/filing; social-security charge only")

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  let y := if m.year == 2025 then 2025 else 2026
  { m with
    families := m.families.map fun f =>
      if f.id != some CzGlobal.FamilyIds.fam22003000EmployerContributions then f else
      { f with run := fun args g prev =>
          let old := f.run args g prev
          if !requested g || outside g then old else old.map (replace y g) }
    unsupported := fun args g =>
      (if requested g && !outside g then
        (m.unsupported args g).filter (fun n => n != "maximum assessment base for social insurance (48 × average wage) not applied")
       else m.unsupported args g) ++
      (if !requested g then [] else if outside g then
        ["2200 employer monthly social-security premium: missing or outside declared sole employee/full-calendar/final-base/claim facts (grade C); existing subtotal retained"]
       else ["2200 employer social-security premium: twelve individually rounded months and explicit age55 claim conditions; existing health premium and other families retained"]) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CzGlobal.EmployerMonthly
