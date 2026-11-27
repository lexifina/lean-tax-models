import BsGlobal.Social

/-! # The Bahamas 2026: National Insurance annual amount status (2100 in the PIT line, 2200)

Regulation 52 determines an indexed ceiling every second July. The Board publishes
$810 weekly effective July 2024, but a July 2026 amount has not been read from
an official year-specific publication. Leave full-year 2026 employed-person and
household employer contributions uncomputed pending that amount. This does not
say that no contribution is due. The 2025 key uses its separate 2024 ceiling. -/

namespace BsGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def note26 : String :=
  "2026 employed-person National Insurance is not computed: regulation 52 requires a July 2026 indexed ceiling, but its official year-specific amount has not been read"
def law26 : String :=
  "no income tax act in force; NI (Contributions) Regulations reg. 52 requires a ceiling determination every second July; July 2026 amount unread"

def out26 (c : Canon) : Out := outWith (fun _ => 0) (· > 0) note26 law26 c

def k26 : Country := { country25 with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "National Insurance (Contributions) Regulations reg. 52: July 2026 indexed ceiling unread; employed-person contribution not computed; no income tax act in force"

/-! Regulation 23(1) assesses each employed person and contribution week.
The indexed July 2026 ceiling is unread, so the full-year 2026 amount cannot
be determined from annual household wages. Age and benefit classes have
additional conditions that the input may lack. -/
/-- Preserve the employer family slot while its 2026 amount is uncomputed. -/
def sscF26 : Family :=
  { name := "2200 National Insurance employer", covers := [.sscEmployer],
    run := fun _ _ _ => [] }

def notes26 (g : CanonGlobal) : List String :=
  (when (g.entity == .company && g.company.payroll > 0) "Company employer National Insurance is not computed: regulation 23(1) assesses each employed person and contribution week; aggregate payroll and headcount lack individual wage bases, ages and retirement-benefit status") ++
  (when (g.household.adults.any (·.wages > 0)) "2026 household employer National Insurance is not computed: regulation 52 requires a July 2026 indexed ceiling, but its official year-specific amount has not been read; age and retirement-benefit classes may have separate rates") ++
  (when (g.household.adults.any (fun a => a.age >= 60 && a.age < 65 && a.wages > 0 && a.wages <= 21060)) "National Insurance employee and employer contributions for an employed person aged 60–64 earning at most half the January–June 2026 wage ceiling depend on retirement-benefit receipt; full-year household amounts are not computed without that status")

#guard BsGlobal.Social.ni.amount 100000 == 2800 && ni25.amount 100000 == 1958
#guard (out26 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 0
#guard (out25 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 1958
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).length == 0

end BsGlobal.Y2026
