import SgGlobal.Pit

/-!
# Singapore 2025: CPF (non-tax) and the skills development levy (3000)
(B: IRAS/SkillsFuture tables.) CPF (CPF Act 1953 First Schedule: employer 17 %) is a compulsory saving in the member's
account: OECD Revenue Statistics treat it as non-tax (cited absence of 2200). Skills Development Levy Act 1979 s. 3(1)-(2):
0.25 % of each employee's monthly wages, at least S$2 and at most S$11.25 (wages capped at S$4,500). The `sdl`
formula uses aggregate annual company payroll and headcount; monthly employee wages, the minimum, wage exclusions
and monthly rounding are not represented. Section 4 concerns exemptions. Foreign worker levy not modelled.
-/

namespace SgGlobal.Social
open TaxKernel TaxKernel.Global

def sdl (bill : Int) (n : Nat) : Int := min (divR .down (25 * bill) BP) (1125 * 12 * (n : Int) / 100)
def sdlF : Family :=
  { name := "3000 skills development levy", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company then [] else
      [charge .payroll "Skills development levy (0.25 %)" g.company.payroll id (fun b => sdl b g.company.employees) (statute := "Skills Development Levy Act 1979 s. 3(1)-(2)")] }

-- CPFAct1953 FirstSchedule/officialCPFBoardTable1, 1Jan2025 and1Jan2026:
-- "Employer's share = Total contribution - Employee's share".
-- The PIT adapter emits this charge; declare coverage without a second charge.
-- Held PDFs SHA2569e4f1b61d69da62752d8b074fab16ad3b503700c5230edfc6752c8a453b50ce0,
-- SHA2567ab21a34bd830be773b5bf39020f590d61e744fb7df6c91922352cef82789496.
def cpfCoverage : Family :=
  { name := "2200 CPF employer contribution", covers := [.sscEmployer],
    run := fun _ _ _ => [] }

def families : List Family := [sdlF, cpfCoverage]

-- CPF remains a compulsory saving in members' accounts. Its employer share
-- is reported as a contribution measure by the household PIT adapter.
def absent : List Absent := []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sdl 1000000 10 == 1350
#guard sdl 100000 10 == 250

end SgGlobal.Social
