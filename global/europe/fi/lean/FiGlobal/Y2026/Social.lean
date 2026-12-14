import FiGlobal.Social
import TaxKernel.WellFormed

/-!
# FI 2026: employer contributions (2200) (builder 5, errata reviewer L fi 12, 13; fi 11 from the ETK page)

* TyEL: Eläketurvakeskus page "Työeläkemaksut" (`baltic/fi/refs/etk_tyoelakemaksut.txt`, captured 19.11.2026),
  "Vahvistetut ... työeläkevakuutusmaksuprosentit ... vuodelle 2026": TyEL kokonaismaksukertymä 24,4 % työtulosta,
  työntekijän maksuosuus 7,3 % (2025: 24,85 %; 7,15 % / 8,65 %). Employer average 2026 taken as 24,4 - 7,3 = 17,10 %
  (grade B: derived from an estimated total; the 2025 model used ETK's stated 17,38 %).
* Sairausvakuutusmaksu: VNa 1026/2025 3 §: 1,91 % of wages paid in 2026 (2025: 1,87 %) (A).
* Työttömyysvakuutusmaksu: laki 1111/2025 (555/1998 18 §, from 1.1.2026): 0,31 % to a payroll of 2 509 500 EUR,
  1,23 % above (2025: 0,20 % / 2 455 500 / 0,80 %) (A); company payroll uses the section 18(1)-(4) bands.
-/

namespace FiGlobal.Y2026.Social
open TaxKernel TaxKernel.Global FiGlobal.Social

def c0_26 : Contribution := Contribution.withContribId ( { c0 with sched := Schedule.flat 1710 }) ⟨"FiGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide
def c1_26 : Contribution := Contribution.withContribId ( { c1 with sched := Schedule.flat 191 }) ⟨"FiGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_26_valid : TaxKernel.Contribution.wf c1_26 = true := by decide
def c2_26 : Contribution := Contribution.withContribId ( { c2 with sched := Schedule.flat 31 }) ⟨"FiGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_26_valid : TaxKernel.Contribution.wf c2_26 = true := by decide

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "TyEL; ETK 2026: kokonaismaksu 24,4 %, työntekijän osuus 7,3 %: työnantajan osuus keskimäärin 17,10 % (derived)"),
   (c1_26, .sscEmployer, "Sairausvakuutuslaki 18 luku 23 §; VNa 1026/2025 3 §: 1,91 % palkasta (2026)"),
   (c2_26, .sscEmployer, "Laki työttömyysetuuksien rahoituksesta 18 § (laki 1111/2025): 0,31 % (palkkasumma enintään 2 509 500 euroa)")]

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, i) => 0 < a.wages ||
    0 < householdForeignInsuranceWages g i "fiForeignHealthInsuranceWages" ||
    0 < householdForeignInsuranceWages g i "fiForeignPensionInsuranceWages" ||
    0 < householdForeignInsuranceWages g i "fiForeignUnemploymentInsuranceWages")).flatMap fun (a, i) =>
    (contribs26.filter (fun (c, _, _) =>
      0 < householdContributionWages g i c a.wages &&
      (!c.isContrib c2_26 || unemploymentHouseholdAgeEligible g.year a.age) &&
      (!c.isContrib c0_26 || pensionHouseholdAgeEligible g.year a.age) &&
      (!c.isContrib c1_26 || healthHouseholdAgeEligible g.year a.age))).map fun (c, o, st) => -- 771/2016 4(2)(2);TyEL4(2)(2);555/1998 12a,2026.
      charge o c.name (householdContributionWages g i c a.wages) id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- 555/1998 18 § (1111/2025), 2026: lower rate 0,31 % "palkkasumman 2 509 500 euroon asti" (bp). -/
def unempLowRate26 : Int := 31
/-- 555/1998 18 § (1111/2025), 2026: "sen ylittävältä osalta 1,23 prosenttia palkasta" (bp). -/
def unempHighRate26 : Int := 123
/-- 555/1998 18 § (1111/2025), 2026, state enterprise: upper part 0,72 % (bp). -/
def unempStateRate26 : Int := 72
/-- 555/1998 18 § (1111/2025), 2026, university (558/2009): upper part 0,79 % (bp). -/
def unempUnivRate26 : Int := 79
/-- 555/1998 18 § (1111/2025), 2026, part owners: 0,31 % on all wages (bp). -/
def unempPartOwnerRate26 : Int := 31
/-- 555/1998 18 § (1111/2025), 2026: wage-bill band "2 509 500 euroon asti" (whole euros). -/
def unempBand26 : Int := 2509500

/-- Law 555/1998 section 18(1)-(4), amended by 1111/2025 from 1 January 2026.
Official XML and complete Finnish operative quotes: owners/FI/law and FIXES.md.
Payroll is the employer's entire insurable wage bill. The existing employer-kind
input distinguishes ordinary, stateEnterprise, university and partOwners (all
wages qualifying); mixed ownership and statutory insurance exclusions need facts. -/
def unemploymentCompany2026 (g : CanonGlobal) : Int :=
  if unemploymentSmallEmployer g then 0 else
  let wages := pos g.company.payroll
  let kind := (g.raw.getObjValAs? String "fiUnemploymentEmployerKind").toOption.getD "ordinary"
  let upperRate := if kind == "stateEnterprise" then unempStateRate26
    else if kind == "university" then unempUnivRate26 else if kind == "partOwners" then unempPartOwnerRate26 else unempHighRate26
  divR .down (unempLowRate26 * min wages unempBand26 + upperRate * pos (wages - unempBand26)) BP

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs26.map fun (c, o, st) =>
    charge o c.name g.company.payroll id
      (fun _ => if c.isContrib c2_26 then unemploymentCompany2026 g else n * c.amount avg)
      (event := "payroll") (level := .social)
      (statute := if c.isContrib c2_26 then
        (if unemploymentSmallEmployer g then "555/1998 sections12a(1)(3),12b; annual coefficients1030/2019,573/2024,952/2025: verified employer-year paid wages within EUR1500; employee contribution retained under12a(2)" else "Law 555/1998 section 18(1)-(4), amended 1111/2025: 2026 employer 0.31% to 2509500 EUR, then 1.23%; state enterprise 0.72%, university 0.79%, qualifying part owners 0.31% flat") else st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .sscSelf],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g ++ yelCharges g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["TyEL employer share 2026 taken as ETK's total 24,4 % less the employee's 7,3 % (it varies by employer size and insurer); accident and group life insurance (insurer tariffs) not modelled"] else [])
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["Unemployment employer charge: in2025/2026 ages above65 are whole-year age exclusions under555/1998 section12a(1)(2). Lower-age and birthday-month allocation, age-date convention at65, total employer payroll exemption and other insurance/status exclusions require further facts."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["2026 unemployment contribution uses total employer insurable payroll and the 2509500 EUR threshold. fiUnemploymentEmployerKind: ordinary (default), stateEnterprise, university, partOwners (all wages qualifying). Mixed ownership, small-employer exemption, age and foreign-insurance exclusions require further facts; company.payroll must already be insurable wages."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

  ++ unemploymentCalendarWagesNotes g
  ++ foreignPensionCoverageNotes g

-- 50 000 of wages: TyEL 8 550 (2025: 8 690), health 955 (935), unemployment 155 (100)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 50000 == 8550
#guard c0.amount 50000 == 8690
#guard c1_26.amount 50000 == 955
#guard c1.amount 50000 == 935
#guard c2_26.amount 50000 == 155
#guard c2.amount 50000 == 100

/- PwC Finland, individual other taxes (last reviewed 24 Jun 2026): "The below-mentioned social security contribution
rates are confirmed for 2026." "The contribution rate is 0.31% up to EUR 2,509,500 of total compensation paid and
1.23% on the exceeding compensation amount." (state-enterprise, university and part-owner rates not stated by PwC.) -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Finland, 2026)
#guard unempLowRate26 = 31 ∧ unempHighRate26 = 123 ∧ unempBand26 = 2509500

end FiGlobal.Y2026.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/vero_sosiaalivakuutusmaksut_20261119.txt: "minipidätys) ja työnantajan sairausvakuutusmaksu pitää periä vakuutuspalkasta. | Verohallinnolle maksettavat | 2026 | 2025 | Työnantajan sairausvakuutusmaksu | 1,91 % | 1,87 % | Vakuutetun sairausvaku", quoted; sairausvakuutusmaksu 2026 1,91 %): earnings 10,000 and 50,000, below any ceiling, bear 191 and 955
#guard FiGlobal.Y2026.Social.c1_26.amount 10000 == 191
#guard FiGlobal.Y2026.Social.c1_26.amount 50000 == 955
-- provenance: statute (law/vero_sosiaalivakuutusmaksut_20261119.txt: "ee myös yrityksen osaomistajaa. Lue lisää työttömyysvakuutuksesta (tyollisyysrahasto.fi) | Työllisyysrahastolle maksettavat | 2026 | 2025 | Työnantajan osuus | 0,31 %, jos palkkoja maksettu enintään 2", quoted; työttömyysvakuutusmaksu 2026 0,31 %): earnings 10,000 and 50,000, below any ceiling, bear 31 and 155
#guard FiGlobal.Y2026.Social.c2_26.amount 10000 == 31
#guard FiGlobal.Y2026.Social.c2_26.amount 50000 == 155
-- B3 social statute tests: end
