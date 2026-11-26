import IdGlobal.Pit

/-!
# Indonesia 2025: employer BPJS contributions (2200)
(official BPJS tables.) PP 46/2015 JHT 3.7 %; PP 45/2015 JP 2 % (wage cap Rp 10,547,400 a month in 2025: 126,568,800 a
year); PP 44/2015 JKK 0.24 % (lowest risk group) and JKM 0.3 %; Perpres 82/2018 jo. 64/2020 health 4 % (cap Rp 12 m a month).
-/

namespace IdGlobal.Social
open TaxKernel TaxKernel.Global

def employer0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then
      if g.year == 2025 && g.company.payroll > 0 then
        [charge .sscEmployer "BPJS JHT (company, 3.7 %)" g.company.payroll pos
          (fun b => divR .down (370 * b) BP) (level := .social) (bearer := .entity)
          (statute := "PP46/2015 Pasal16(1)(b),17: employer3.7% of basic pay and fixed allowances; https://peraturan.go.id/id/pp-no-46-tahun-2015")]
      else [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "BPJS JHT (3.7 %)" a.wages pos (fun b => divR .down (370 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 46/2015 Pasal 16"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "BPJS JP (2 %)" a.wages (fun w => min (pos w) 126568800) (fun b => divR .down (200 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 45/2015 Pasal 28"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "BPJS JKK (0.24 %) + JKM (0.3 %)" a.wages pos (fun b => divR .down (54 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 44/2015 Pasal 16, 18"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "BPJS Kesehatan (4 %)" a.wages (fun w => min (pos w) 144000000) (fun b => divR .down (400 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Perpres 82/2018 Pasal 30 jo. Perpres 64/2020")) }

/-- Monthly contribution schedule for enrolled non-wage JHT participants.
PP46/2015 art18 and Annex: 33 income bands, minimum20000 and maximum414000IDR.
https://peraturan.go.id/id/pp-no-46-tahun-2015 (official held statute).
Income is the participant's assessed steady monthly income; enrolment is an explicit fact. -/
def bpuMonthly (income : Int) : Int :=
  if income < 1100000 then 20000 else
  if income < 2700000 then 24000 + 4000 * ((income - 1100000) / 200000) else
  if income < 8200000 then 59000 + 10000 * ((income - 2700000) / 500000) else
  if income < 20200000 then 174000 + 20000 * ((income - 8200000) / 1000000) else 414000

def bpuJht (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.entity == .company || !(g.raw.getObjValAs? Bool "idBpuJhtEnrolled").toOption.getD false then [] else
  (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, k) =>
    charge .sscSelf "BPJS JHT (BPU)" a.selfEmployment pos
      (fun b => 12 * bpuMonthly (b / 12)) (event := s!"adult {k + 1}") (level := .social) (bearer := .entity)
      (statute := "PP46/2015 Pasal18,21 andAnnex: enrolled non-wage participant income-class monthly JHT; https://peraturan.go.id/id/pp-no-46-tahun-2015")

def fam0 : Family :=
  { employer0 with
    covers := [.sscEmployer, .sscSelf]
    run := fun args g pit => employer0.run args g pit ++ bpuJht g }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax in Indonesia (registry: not levied)" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000000 }] } } []).map (·.due) == [3700000, 2000000, 540000, 4000000]

end IdGlobal.Social
