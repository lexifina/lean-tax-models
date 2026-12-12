import IdGlobal.Pit
import TaxKernel.Keys

/-!
# Indonesia 2025: employer BPJS contributions (2200)
(B, official BPJS tables.) PP 46/2015 JHT 3.7 %; PP 45/2015 JP 2 % (wage cap Rp 10,547,400 a month in 2025: 126,568,800 a
year); PP 44/2015 JKK 0.24 % (lowest risk group) and JKM 0.3 %; Perpres 82/2018 jo. 64/2020 health 4 % (cap Rp 12 m a month).
-/

namespace IdGlobal.Social
open TaxKernel TaxKernel.Global

/-- Uses the country PIT parser on the verbatim 1.x household retained by `CanonGlobal`; no kernel 2.x-only
`employerOf` identifier is needed in this 2025 module. PP 44/2015 Pasal 16(1): “tingkat risiko sangat rendah:
0,24%”, “rendah: 0,54%”, “sedang: 0,89%”, “tinggi: 1,27%”, “sangat tinggi: 1,74% dari Upah sebulan”. -/
def jkkRate (g : CanonGlobal) (k : Nat) : Option Int := IdTax.employerJkkRateForAdult g.household k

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
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
        match jkkRate g k with
        | some r => [charge .sscEmployer "BPJS JKK (employer risk class)" a.wages pos (fun b => divR .down (r * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 44/2015 Pasal 16 and Lampiran I")]
        | none => [])
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "BPJS JKM (0.3 %)" a.wages pos (fun b => divR .down (30 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 44/2015 Pasal 18"))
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
  [{ oecd := .payroll, why := "No payroll tax in Indonesia (registry: not levied); grade B" }]

def notes : List String := []

def riskClassNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (_, k) =>
      match IdTax.employerRiskClassInput g.household k with
      | none =>
          match g.household.raw.getObjVal? TaxKernel.K.«idJkkRiskLevel».name with
          | .ok (.str level) => [s!"2200 BPJS JKK: adult {k + 1}: household risk level {level} used under PP 44/2015 Pasal 16(1); no adult class stated"]
          | .ok _ => [s!"2200 BPJS JKK: adult {k + 1}: household risk level unread; JKK not computed"]
          | .error _ => [s!"2200 BPJS JKK: adult {k + 1}: employerRiskClass is absent; PP 44/2015 sets no missing-class default; lowest-risk class I is assumed"]
      | some cls => if (IdTax.employerJkkRateForClass cls).isSome then [] else
          [s!"2200 BPJS JKK: adult {k + 1}: class {cls} is outside I-V; JKK not computed"]

def unsupported (_ : List String) (g : CanonGlobal) : List String := riskClassNotes g

private def classProbe (w : Int) (cls : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":2025,\"adults\":[{\"wages\":" ++ toString w ++ (if cls == "" then "" else ",\"employerRiskClass\":\"" ++ cls ++ "\"") ++ "}]}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

private def numericClassProbe (w : Int) (cls : Nat) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":2025,\"adults\":[{\"wages\":" ++ toString w ++ ",\"employerRiskClass\":" ++ toString cls ++ "}]}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def classProbeDues (w : Int) (cls : String) : List Int := (fam0.run [] (classProbe w cls) []).map (·.due)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard classProbeDues 100000000 "" == [3700000, 2000000, 240000, 300000, 4000000]
#guard classProbeDues 100000000 "I" == [3700000, 2000000, 240000, 300000, 4000000]
#guard classProbeDues 100000000 "II" == [3700000, 2000000, 540000, 300000, 4000000]
#guard classProbeDues 100000000 "III" == [3700000, 2000000, 890000, 300000, 4000000]
#guard classProbeDues 100000000 "IV" == [3700000, 2000000, 1270000, 300000, 4000000]
#guard classProbeDues 100000000 "V" == [3700000, 2000000, 1740000, 300000, 4000000]
#guard jkkRate (numericClassProbe 100000000 5) 0 == some 174
#guard (riskClassNotes (classProbe 100000000 "")).length == 1
#guard (riskClassNotes (classProbe 100000000 "V")).isEmpty
#guard classProbeDues 100000000 "9" == [3700000, 2000000, 300000, 4000000]
#guard (riskClassNotes (classProbe 100000000 "9")).length == 1

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000000 }] } } []).map (·.due) == [3700000, 2000000, 240000, 300000, 4000000]

end IdGlobal.Social
