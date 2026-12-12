import LvGlobal.Model
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Latvian employer wage contributions, 2022, 2023 and 2024

National rule: VSAOI likums 14(1), 14(5), 18(1), 20(1).
Official redactions as of 1 January in EACH year:
https://likumi.lv/ta/id/45466-par-valsts-socialo-apdrosinasanu/redakcijas-datums/2022/01/01
SHA256 a53ddaf499f19e685b899605d0957ab1d90581d44dfdd082e5b8ab8404cf3808
https://likumi.lv/ta/id/45466-par-valsts-socialo-apdrosinasanu/redakcijas-datums/2023/01/01
SHA256 9d3497a9bce9bbeef03c1e89933ede9540d410fdd086267995f7e5d3d49d7c42
https://likumi.lv/ta/id/45466-par-valsts-socialo-apdrosinasanu/redakcijas-datums/2024/01/01
SHA256 1f132f94249d302ce5412fa807d25c21217f885f3b8b1b31894287fe26073613

In EACH of 2022/2023/2024, 18(1): "ja darba ņēmējs tiek apdrošināts
visiem sociālās apdrošināšanas veidiem ... 23,59 procentus maksā darba devējs".
14(5): "objekta maksimālais apmērs gadā ir 78 100 euro".
14(1): "visi algotā darbā aprēķinātie ienākumi, no kuriem jāietur
iedzīvotāju ienākuma nodoklis, neatskaitot neapliekamo minimumu".
20(1): "par katru darba ņēmēju, reizinot iemaksu objektu ar obligāto
iemaksu likmi ... ja darba ņēmējs ir apdrošināts visos sociālās apdrošināšanas veidos".

This module answers the ordinary fully insured employee wage profile only.
The input lvEmployerOrdinaryAnnualBase=true confirms wages are the final
annual employer contribution base for this profile, including any required
minimum assessment; without that fact the historical family remains grade C.
The existing lvPensioner fact, lvEmployerPartialInsurance=true or
lvEmployerMinimumAssessment=true declares a case outside this profile.
Minimum quarterly assessments require employment/other-employer facts;
pensioners and partial insurance require the applicable Cabinet rate.
Those cases stay grade C. Non-cash exempt payments, solidarity tax and
company payroll distributions are not part of the historical family.
Other historical tax families and historical global PIT remain unread.
The unchanged legacy executable continues to answer its historical PIT years.
The 2025 and 2026 dated models remain byte-identical.
-/
namespace LvGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

/-- VSAOI18(1): "23,59 procentus"; VSAOI14(5): "78 100 euro",
read independently in official 2022, 2023 and 2024 redactions above. -/
def contribution : Contribution :=
  { name := "VSAOI (darba devējs)", sched := Schedule.flat 2359, ceiling := 78100 }

-- provenance: property (well-formedness of the parameter record)
theorem contribution_valid : TaxKernel.Contribution.wf contribution = true := by decide

def outsideProfile (g : CanonGlobal) : Bool :=
  !(g.household.bool? "lvEmployerOrdinaryAnnualBase").getD false ||
  g.entity == .company ||
  (g.household.bool? "lvPensioner").getD false ||
  (g.household.bool? "lvEmployerPartialInsurance").getD false ||
  (g.household.bool? "lvEmployerMinimumAssessment").getD false

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outsideProfile g then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    charge .sscEmployer contribution.name a.wages id contribution.amount
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := s!"VSAOI14(1),(5),18(1),20(1); {y}-01-01 official redaction: fully insured employee, 23.59%, annual base78100EUR")

def family (y : Nat) : Family :=
  { name := "2200 VSAOI employer wages", covers := [.sscEmployer],
    run := fun _ g _ => charges y g }

def profileNotes (g : CanonGlobal) : List String :=
  if outsideProfile g then
    ["2200 VSAOI employer wages: case outside historical fully insured employee profile (grade C); final ordinary annual base not declared, or company/pensioner/partial insurance/minimum assessment declared"]
  else ["Historical employer wages: fully insured employee profile; quarterly minimum assessments, exempt non-cash payments, solidarity tax and other insurance categories not modelled"]

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => profileNotes g,
    notes := [s!"{y}: historical employer wages only, official VSAOI redaction read; other global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => LvGlobal.model.forYear (plan y)) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contribution.amount 50000 == 11795
#guard contribution.amount 78100 == 18423
#guard contribution.amount 100000 == 18423
#guard (plan 2022).year == 2022
#guard (plan 2023).year == 2023
#guard (plan 2024).year == 2024
end LvGlobal.HistoricalEmployer
