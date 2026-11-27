import NpGlobal.Pit

/-!
# Nepal FY 2081/82: employer social security (2200), not computed


Official national sources: Contribution Based Social Security Act 2074, SSF catalogue
https://ssf.gov.np/list/act_regulation/contribution-based-social-security-act-2074 ; held PDF
https://ssf.gov.np/images/news/17655918798529_%E0%A4%AF%E0%A5%8B%E0%A4%97%E0%A4%A6%E0%A4%BE%E0%A4%A8%E0%A4%AE%E0%A4%BE%20%E0%A4%86%E0%A4%A7%E0%A4%B0%E0%A4%BF%E0%A4%A4%20%E0%A4%B8%E0%A4%BE%E0%A4%AE%E0%A4%BE%E0%A4%9C%E0%A4%BF%E0%A4%95%20%E0%A4%B8%E0%A5%81%E0%A4%B0%E0%A4%95%E0%A5%8D%E0%A4%B7%E0%A4%BE%20%E0%A4%90%E0%A4%A8%2C%20%E0%A5%A8%E0%A5%A6%E0%A5%AD%E0%A5%AA.pdf,
SHA256 73bc8c4461cd94de6539b858cb81dd52b98a3b28c8aca8502c31cc2e9308bda8.
The held official Procedure 2075 fifth-amendment consolidation (approved 2081/09/10),
page 17, section 25, states: “रोजगारदाताले श्रमिकको आधारभूत पारिश्रमिकबाट ११ प्रतिशत रकम
कट्टी गरी सो रकममा श्रमिकको आधारभूत पारिश्रमिकको २० प्रतिशत रकम थप गरी कुल ३१ प्रतिशत
रकम कोषमा जम्मा गर्नेछन्”. The employer 20 % and employee 11 % rates apply to basic
remuneration; this current provision is for FY 2082/83, not a full-year FY 2081/82 rule.
The PDF is at
https://ssf.gov.np/images/news/17406520344566_Social%20Security%20Operation%20Procedure%202075%20with%205th%20ammendment.pdf,
SHA256 861063f57916d1c614d78cc83374e74546610d641caa40a533a71cef2511fda1.
Its amendment note says “चौथो संशोधन २०८२ बैशाख १ गते बाट प्रारम्भ हुनेछ” and
“पाँचौ संशोधन २०८२ बैशाख १ गतेबाट प्रारम्भ हुनेछ”; section 25 is footnoted
“चौथो संशोधनद्वारा संशोधित”. The preceding section 25 text is not held. FY 2081/82
crosses that effective date; annual wages cannot be split by month to apply the prior and
amended rules. Under Act sections 2(छ), 4(1), and 4(3), eligible income is basic
remuneration, a listed employer contributes for each employed worker, and contribution
is deposited monthly unless otherwise directed.

Conditions/status for FY 2081/82: listed-employer and worker participation, per-worker
basic remuneration, and monthly effective period are not established by the aggregate
annual inputs. Prior section 25 rates are unread and not modelled. Company aggregate
payroll lacks per-worker facts. This national 2025 family therefore emits no calculated
employer amount and reports the limitation. The separate 2026 family in
NpGlobal/Y2026/Model.lean uses the current section 25 with npSSF and explicit basic
salary inputs; it is not changed here.
-/

namespace NpGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ _ _ => [] }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if g.company.employees > 0 || g.company.payroll > 0 then
      ["Nepal FY 2081/82 employer social security is not computed for aggregate company payroll: per-worker participation, basic remuneration, and monthly period facts are unavailable."]
    else []
  else if g.household.adults.any (fun a => a.wages > 0) then
    ["Nepal FY 2081/82 employer social security is not computed: official Procedure 2075 section 25 was amended effective 2082 Baisakh 1, the preceding text is unavailable, and annual payroll inputs cannot resolve the monthly period-specific rule."]
  else []


end NpGlobal.Social
