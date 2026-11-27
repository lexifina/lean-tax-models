import R4Common

/-! # ZM 2025: Social (P3-P7; generated from specs/pkgs/zm.json)

NAPSA employer contribution (5 % up to the 2025 ceiling K34 164 a month) (National Pension Scheme Act 1996 (Cap. 256); NAPSA public notice 'Revision in Contribution Ceiling for the Year 2025' (7 Jan 2025) [text version: NAPSA notice of 7 January 2025 (2025 ceiling)]): NAPSA 2025 notice: maximum monthly employee contribution K1 708.20 at 5 % (ceiling 34 164 = 4 x NAE 8 541); NAPSA contributions page: 'Employee: 5 % of gross earnings Employer: 5 % of gross earnings'.

Skills Development Levy (0,5 % of gross emoluments) (Skills Development Levy Act No. 46 of 2016 s. 4 (1) (from 1 Jan 2017), as amended by Act No. 13 of 2017 (sha256 718aaa44...) and Act No. 24 of 2020 s. 2 (sha256 966825e2...): s. 4 (1) 'A skills development levy at the rate of 0.5 percent shall be charged' on gross emoluments paid by an employer; s. 4 (3) 'A levy payable by an employer shall not be deducted from the emoluments of an employee.' Unchanged in 2025 & 2026).

National Health Insurance contribution, employer share (1 % of basic salary) (National Health Insurance Act No. 2 of 2018; National Health Insurance (General) Regulations, S.I. No. 63 of 2019, reg. 9 (read: contribution 'at the rates set out in the Third Schedule'; the Third Schedule page is missing from the only copies reached, both truncated at 1 MiB); rate from NHIMA 'Registration steps' quoting the Third Schedule (copy of 2021-09-18, 'Basic Pay 1% Employee Contribution 1% Employer Contribution'); official secondary): Reg. 9: 'An employer ... shall pay to the Scheme a contribution consisting of the employer's contribution and the employee's contribution at the rates set out in the Third Schedule.' NHIMA: 'The third schedule of the regulations sets out the contribution rates ... Payroll Based 1% of Basic Salary'. (FT 4 gap). -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Employer social contribution capped at `capAnnual` per employee (`capAnnual < 0`: uncapped), rounded to nearest whole Kwacha (`divR .halfUp`), matching Zambia's ngwee-denominated statutory rates (National Pension Scheme Act Cap. 256 / NAPSA notices & National Health Insurance Act No. 2 of 2018 / SI 63 of 2019 reg. 9) with no whole-Kwacha downward truncation. -/
def zmPayrollCapFamily (oecd : Oecd) (name : String) (rateBp capAnnual : Int) (statute : String) (level : Level := .social) : Family :=
  { name := s!"{oecd.code} {name}", covers := [oecd],
    run := fun _ g _ =>
      let capOf : Int → Int := fun w => if capAnnual < 0 then w else min w capAnnual
      if g.entity == .company then
        (if g.company.payroll ≤ 0 then [] else
          let b := if capAnnual < 0 || g.company.employees == 0 then g.company.payroll
                   else min g.company.payroll (capAnnual * g.company.employees)
          [charge oecd name b id (fun x => divR .halfUp (rateBp * pos x) BP) (event := "payroll")
            (level := level) (statute := statute)])
      else
        (g.household.adults.zipIdx.filter (fun (a, _) => a.wages > 0)).map fun (a, i) =>
          charge oecd name (capOf a.wages) id (fun x => divR .halfUp (rateBp * pos x) BP) (event := s!"adult {i + 1}")
            (level := level) (bearer := .employer) (statute := statute) }

def napsa : Family :=
  zmPayrollCapFamily .sscEmployer "NAPSA employer contribution (5 % up to the 2025 ceiling K34 164 a month)" 500 (409968) "National Pension Scheme Act 1996 (Cap. 256); NAPSA public notice 'Revision in Contribution Ceiling for the Year 2025' (7 Jan 2025) [text version: NAPSA notice of 7 January 2025 (2025 ceiling)]" (level := .social)

def napsaT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 819936, employees := 1 } }
#guard ((napsa.run [] napsaT []).map (·.due)) == [20498]

/-- Skills Development Levy Act No. 46 of 2016 s. 6 (1) (b) (sha256
`e213415d73175bf5a42a2a01c9464a4f7fad18fca545b9d5f88c6de503b6d754`; unchanged in 2025 & 2026, only Acts 13/2017 & 24/2020
enacted): `"The levy is not payable by— (b) an employer whose annual turnover is below eight hundred thousand kwacha"`.
Applies when company turnover is explicitly provided and `< 800 000` (leaves ordinary 0.5 % SDL on at `>= 800 000` or when
turnover is omitted). -/
def sdlExemptTurnover (g : CanonGlobal) : Bool :=
  if g.entity != .company then false
  else if g.company.turnover > 0 then g.company.turnover < 800000
  else
    match g.raw.getObjVal? "company" with
    | .ok cj =>
      match cj.getObjVal? "turnover" with
      | .ok (.num _) => g.company.turnover < 800000
      | _ => false
    | _ => false

def sdl : Family :=
  let base := R4.payrollFamily .payroll "Skills Development Levy (0,5 % of gross emoluments)" 50 "Skills Development Levy Act No. 46 of 2016 ss. 4 (1), 6 (1) (b) (0.5 % of gross emoluments; exempt where annual turnover is below K800 000) as amended by Act No. 13 of 2017 and Act No. 24 of 2020 s. 2 (s. 4 (3): employer bears levy, not deductible from employee emoluments; primary Acts &, zm_node8676)" (level := .central)
  { base with
    run := fun args g ps => if sdlExemptTurnover g then [] else base.run args g ps }

def sdlT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
def sdlTBelow : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 200000, turnover := 799999 } }
def sdlTAt : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 200000, turnover := 800000 } }
#guard ((sdl.run [] sdlT []).map (·.due)) == [5000]
#guard ((sdl.run [] sdlTBelow []).map (·.due)) == []
#guard ((sdl.run [] sdlTAt []).map (·.due)) == [1000]

def nhima : Family :=
  zmPayrollCapFamily .sscEmployer "National Health Insurance contribution, employer share (1 % of basic salary)" 100 (-1) "National Health Insurance Act No. 2 of 2018; National Health Insurance (General) Regulations, S.I. No. 63 of 2019, reg. 9 (read: contribution 'at the rates set out in the Third Schedule'; the Third Schedule page is missing from the only copies reached, both truncated at 1 MiB); rate from NHIMA 'Registration steps' quoting the Third Schedule (copy of 2021-09-18, 'Basic Pay 1% Employee Contribution 1% Employer Contribution'); official secondary" (level := .social)

def nhimaT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((nhima.run [] nhimaT []).map (·.due)) == [10000]

def socialNotes (_ : CanonGlobal) : List String :=
  ["Skills Development Levy Act No. 46 of 2016 s. 6 (1) (b) (< K800 000 annual turnover exemption) modelled when company.turnover is given (2025 & 2026); s. 6 (1) (a) (public service/local authority) and s. 6 (1) (c) (approved PBO) exemptions not separately flagged"]

end ZmGlobal
