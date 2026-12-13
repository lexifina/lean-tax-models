import BsGlobal.Social

/-! # The Bahamas 2026: National Insurance annual amount status (2100 in the PIT line, 2200)

Regulation 52 determines an indexed ceiling every second July. The Board publishes
$810 weekly effective July 2024, but a July 2026 amount has not been read from
an official year-specific publication. Leave full-year 2026 employed-person and
household employer contributions uncomputed pending that amount. This does not
say that no contribution is due. The 2025 key uses its separate 2024 ceiling. -/

namespace BsGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

/-- 2026 (model quality sweep, 1 Dec 2026): the year's insurable wages, half under the $810 weekly ceiling (January to
June) and half under $830 from 1 July 2026 (the Board's biennial reg. 52 review: The Tribune, 4 June 2026, "the weekly
insurable wage ceiling will increase from $810 to $830"; monthly $3,510 to $3,597; about 93 cents a week more for an
employee, i.e. 4.65 %), wages spread evenly over 52 weeks. Rates unchanged: employee 3.9 % + 0.75 %, employer 5.9 % +
0.75 % (S.I. 37/2024 Fifth Schedule, reg. 23 (1A)). -/
def insurable26 (w : Int) : Int := min (pos w) (810 * 52) / 2 + min (pos w) (830 * 52) / 2
def ee26 (w : Int) : Int := insurable26 w * 465 / 10000
def er26 (w : Int) : Int := insurable26 w * 665 / 10000

def note26 : String :=
  "NI ceiling $810 weekly to June 2026 and $830 from July 2026 (reg. 52 biennial review; The Tribune, 4 June 2026): contributions capped there, half the year at each"
def law26 : String :=
  "no income tax act in force; NI (Contributions) Regulations Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23 (1A) 0.75 %; reg. 52 ceiling $810 weekly to June 2026, $830 from July 2026 (The Tribune, 4 June 2026)"

def out26 (c : HouseholdLine) : Out := outWith ee26 (· > 810 * 52) note26 law26 c

def k26 : Country := { country25 with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "National Insurance (Contributions) Regulations Fifth Schedule (S.I. 37/2024) and reg. 23 (1A): employed person 4.65 %; reg. 52 ceiling $810 weekly to June 2026, $830 from 1 July 2026 (The Tribune, 4 June 2026); no income tax act in force"

/-! Regulation 23(1) assesses each employed person and contribution week.
The indexed July 2026 ceiling is unread, so the full-year 2026 amount cannot
be determined from annual household wages. Age and benefit classes have
additional conditions that the input may lack. -/
/-- The employer's 6.65 % on the same insurable wages (adults 65 and over, and those 60-64 at or below half the ceiling,
left out as in the 2025 family). -/
def sscF26 : Family :=
  { name := "2200 National Insurance employer", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) =>
          a.wages > 0 && a.age < 65 && !(a.age >= 60 && a.wages <= 21060)).map fun (a, k) =>
        charge .sscEmployer "National Insurance (employer)" a.wages insurable26 (fun b => b * 665 / 10000)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 5.9 % + reg. 23 (1A) 0.75 % = 6.65 %; reg. 52 ceiling $810 weekly to June 2026, $830 from 1 July 2026 (The Tribune, 4 June 2026)") }

def notes26 (g : CanonGlobal) : List String :=
  (when (g.entity == .company && g.company.payroll > 0) "Company employer National Insurance is not computed: regulation 23(1) assesses each employed person and contribution week; aggregate payroll and headcount lack individual wage bases, ages and retirement-benefit status") ++
  (when (g.household.adults.any (·.wages > 0)) "employer NI 6.65 % to the $810 weekly ceiling (January-June 2026) and $830 (from July 2026); employed persons 65 and over have separate retirement-benefit-dependent rates and are left out") ++
  (when (g.household.adults.any (fun a => a.age >= 60 && a.age < 65 && a.wages > 0 && a.wages <= 21060)) "National Insurance employee and employer contributions for an employed person aged 60–64 earning at most half the January–June 2026 wage ceiling depend on retirement-benefit receipt; full-year household amounts are not computed without that status")

/-- Self-employed National Insurance, 2026 (2 Dec 2026). NI (Contributions) Regulations reg. 30 (1): a self-employed
person pays «at the rates set out in the Fifth Schedule in relation to his income from self-employment for the year
ended the thirty-first day of December immediately preceding that contribution week»; Fifth Schedule (S.I. 37/2024):
«Self-employed persons under 65 years and not in receipt of retirement benefit», income, 8.8 %; reg. 30 (1A)
(S.I. 37/2024): «a rate of contribution increase of one and one half percent ... which shall be paid by
self-employed persons commencing the 1st day of July 2024»: 10.3 %. The income is insurable to the reg. 52 ceiling
($810 a week to June 2026, $830 from July 2026). `selfEmployment` is taken as the income of the preceding calendar
year (a steady business); the first-year rule of the proviso and the classes of persons 65 and over or in receipt
of retirement benefit are not applied. -/
def seNi26 (s : Int) : Int := insurable26 s * 1030 / 10000

def seF26 : Family :=
  { name := "2300 Self-employed National Insurance (reviewer G3)", covers := [.sscSelf],
    run := fun _ g _ => if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        if a.selfEmployment > 0 && a.age < 65 then
          some (charge .sscSelf "National Insurance (self-employed)" a.selfEmployment insurable26 (fun b => b * 1030 / 10000)
            (event := s!"adult {k + 1}") (level := .social)
            (statute := "NI (Contributions) Regulations reg. 30 (1), (1A) and Fifth Schedule (S.I. 37/2024): self-employed person under 65 not in receipt of retirement benefit 8.8 % + 1.5 % = 10.3 % of income; reg. 52 ceiling $810 weekly to June 2026, $830 from 1 July 2026"))
        else none }

def seNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.selfEmployment > 0) then
    ["2300 Self-employed National Insurance: selfEmployment is taken as the income of the preceding calendar year (reg. 30 (1)) and the person as under 65 and not in receipt of retirement benefit (10.3 %); the first-year rule of the reg. 30 (1) proviso is not applied; persons 65 and over are not computed"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard seNi26 60000 == 4391 && seNi26 20000 == 2060 && seNi26 0 == 0
#guard (seF26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, selfEmployment := 60000 }] } } []).map (·.due) == [4391]
#guard BsGlobal.Social.ni.amount 100000 == 2800 && ni25.amount 100000 == 1958
#guard insurable26 100000 == 42640 && ee26 100000 == 1982 && er26 100000 == 2835 && ee26 20000 == 930
#guard (out26 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 1982
#guard (out25 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 1958
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 100000 }] } } []).map (·.due) == [2835]

-- provenance: statute (NI (Contributions) Regs Fifth Schedule (S.I. 37/2024), reg. 23 (1A), reg. 30 (1A); reg. 52 ceiling $810 weekly to June 2026, $830 from July 2026; 52 even weeks)
-- er26 37123: 37123/2 = 18561, twice 37122; 37122*665/10000 = 2468.6 -> 2468
-- seNi26 100000: 42120/2 + 43160/2 = 42640; 42640*1030/10000 = 4391.92 -> 4391
-- sscF26 age 64, 21061: 10530*2 = 21060; 21060*665/10000 = 1400.49 -> 1400; age 64, 21060 and age 65: left out
-- out26 ceiling note: 42121 > 810*52 = 42120 gives one note; 42120 none
#guard er26 37123 == 2468
#guard seNi26 100000 == 4391
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ age := 64, wages := 21061 }] } } []).map (·.due) == [1400]
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ age := 64, wages := 21060 }] } } []).map (·.due) == []
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ age := 59, wages := 21060 }] } } []).map (·.due) == [1400]
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ age := 65, wages := 30000 }] } } []).map (·.due) == []
#guard (seF26.run [] { id := "t", household := { id := "t", adults := [{ age := 65, selfEmployment := 60000 }] } } []).map (·.due) == []
#guard (seF26.run [] { id := "t", household := { id := "t", adults := [{ age := 64, selfEmployment := 60000 }] } } []).map (·.due) == [4391]
#guard (out26 { id := "t", adults := [{ age := 40, wages := 42121 }] }).unsupported.length == 1
#guard (out26 { id := "t", adults := [{ age := 40, wages := 42120 }] }).unsupported.length == 0
#guard (notes26 { id := "t", household := { id := "t", adults := [{ age := 64, wages := 21060 }] } }).length == 2
#guard (notes26 { id := "t", household := { id := "t", adults := [{ age := 64, wages := 21061 }] } }).length == 1
#guard (notes26 { id := "t", household := { id := "t", adults := [{ age := 65, wages := 21060 }] } }).length == 1

end BsGlobal.Y2026
