import EgGlobal.Social

/-! # Egypt 2026: employer social insurance contributions (2200)

Research eg.json entry 2 (B; RESEARCH_ERRATA 2026-11-22 eg 2): the employer shares of Law 148/2019 (arts 19 (1) (a),
36 (2), 46, 70 (1) (a) (2), 86 (1); 18.75 % as in 2025) are charged on the same contribution wage as the employee share,
so the NOSI notice of 30/11/2025 raising the monthly limits to EGP 2,700 - 16,700 from 1 January 2026 applies: annual
ceiling 16,700 x 12 = 200,400 (2025: 174,000). The rate is the 2025 build's (the art. 19 seven-year step not re-read);
Companybranchandordinaryhouseholdfloorrestoredbyy26b after2025modelupdate; inheritedprivatecoverage/rate/roundingassumptionsqualifiedbelow. -/

namespace EgGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def egCap26 : Int := 16700 * 12

/-- NOSI30Nov2025notice read:2700..16700monthly from1Jan2026.
Ordinaryprivateinsuredemployee/equalmonthlywages profile; inheritedfloor
application/aggregate18.75%/wholeannualEGProunding carried forward,2026unverified.
Companiesneedknownpositiveheadcount; sameper-personbasisasordinaryhouseholds. -/
def employerWage26 (w : Int) : Int :=
  if w ≤ 0 then 0 else min egCap26 (max (2700 * 12) w)

def socialEvidence26 : String :=
  "NOSI2025-11-30officialnotice:contributionwage2700..16700monthly from1Jan2026; Law148/2019privateemployee aggregate18.75% carried forward,2026unverified; minimumapplication/equalmonthlyprofile retained"

def social26 : Family :=
  { EgGlobal.social with
    run := fun _ g _ =>
      if g.entity == .company then
        if g.company.payroll ≤ 0 || g.company.employees == 0 then [] else
        let n : Int := g.company.employees
        let w := g.company.payroll / n
        [charge .sscEmployer "اشتراكات التأمين الاجتماعي (صاحب العمل)" g.company.payroll
          (fun _ => n * employerWage26 w)
          -- art. 70(1)(a)(2): sickness 3.25 % uncapped; remaining 15.5 % capped at egCap26 (art. 115)
          (fun _ =>
            let capped := n * divR .down (1550 * employerWage26 w) BP
            let health := n * divR .down (325 * (pos w)) BP
            capped + health)
          (level := .social) (bearer := .entity) (statute := socialEvidence26)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "اشتراكات التأمين الاجتماعي (صاحب العمل)" a.wages employerWage26
            -- art. 70(1)(a)(2): sickness 3.25 % uncapped; remaining 15.5 % capped at egCap26 (art. 115)
            (fun b =>
              let capped := divR .down (1550 * b) BP
              let health := divR .down (325 * (pos a.wages)) BP
              capped + health)
            (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := socialEvidence26) }

def socialNotes26 (g : CanonGlobal) : List String :=
  if g.company.payroll > 0 || g.household.adults.any (·.wages > 0) then
    ["OrdinaryprivateLaw148coverageoutsidethecomprehensivehealthsystem; NOSI2026monthly2700..16700read. Aggregate18.75%/floorapplication/equalmonthlywages/wholeannualEGProunding carried forward,2026unverified. Knownpositivecompanyheadcount required; variableperiods/injuryclasses/government/temporary/medicalexemptionsnotpriced."] else []

def socialFamilies26 : List Family := [social26]

#guard egCap26 == 200400
private def hh (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }
/- above both ceilings: 200 400 x 18.75 % in 2026, 174 000 x 18.75 % in 2025 -/
#guard (social26.run [] (hh 300000) []).map (·.due) == [37575]
#guard (EgGlobal.social.run [] (hh 300000) []).map (·.due) == [32625]
/- between the ceilings (15 000 a month): capped in 2025 only -/
#guard (social26.run [] (hh 180000) []).map (·.due) == [33750]
#guard (EgGlobal.social.run [] (hh 180000) []).map (·.due) == [32625]
/- below both: equal -/
#guard (social26.run [] (hh 100000) []).map (·.due) == [18750]
#guard (EgGlobal.social.run [] (hh 100000) []).map (·.due) == [18750]

end EgGlobal.Y2026
