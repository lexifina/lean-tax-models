import R4Common
import TaxKernel.Global2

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
Applies when company turnover (`company.turnover`) or household employee's employer turnover (`adult.employerTurnover`,
kernel 2.7.0 `employerOf`) is explicitly provided and `< 800 000` (leaves ordinary 0.5 % SDL on at `>= 800 000` or when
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

/-- Skills Development Levy Act No. 46 of 2016 s. 6 (1) (a) & (c) (sha256
`e213415d...`, as amended by Act No. 13 of 2017 s. 2, sha256 `718aaa44...`;
unchanged 2025 & 2026):
* s. 6 (1) (a): `"an employer in the public service or a local authority;"`
* s. 6 (1) (c): `"a public benefit organisation approved as such under the Income Tax Act, exclusively established for
  the purpose of providing a public benefit or an organisation exempted from income taxation under any other written law."` -/
def sdlExemptTags : List String :=
  ["public", "publicService", "government", "localAuthority", "charity", "pbo", "publicBenefitOrganisation"]

def sdlHasExemptTag (tags : List String) : Bool :=
  tags.any (fun s => sdlExemptTags.contains s)

def sdlExemptEntity (g : CanonGlobal) : Bool :=
  -- Skills Development Levy Act No. 46 of 2016 s. 6 (1) (a) & (c) (Act 13/2017 s. 2)
  let secs := (jsonStrings (g.raw.getObjValD "company") "sector").getD []
  let ek := strField g.raw "entityKind" ""
  sdlHasExemptTag secs || sdlHasExemptTag g.company.flags || sdlExemptTags.contains ek

def sdlAdultExempt (g : CanonGlobal) (i : Nat) : Bool :=
  -- Skills Development Levy Act No. 46 of 2016 s. 6 (1) (a)-(c): turnover < K800,000 or public-service/local-authority/approved-PBO employer
  let ef := employerOf g i
  (0 ≤ ef.turnover && ef.turnover < 800000) || sdlHasExemptTag (ef.sectors.getD [])

def sdlStatute : String :=
  "Skills Development Levy Act No. 46 of 2016 ss. 4 (1), 6 (1) (a)-(c) (0.5 % of gross emoluments; exempt for public service/local authority, employer annual turnover below K800 000, and approved PBO / income-tax-exempt organisation) as amended by Act No. 13 of 2017 s. 2 and Act No. 24 of 2020 s. 2 (s. 4 (3): employer bears levy, not deductible from employee emoluments; primary Acts &, zm_node8676)"

def sdl : Family :=
  { name := "3000 Skills Development Levy (0,5 % of gross emoluments)", covers := [.payroll],
    run := fun _ g _ =>
      if g.entity == .company then
        if sdlExemptTurnover g || sdlExemptEntity g || g.company.payroll ≤ 0 then [] else
        [charge .payroll "Skills Development Levy (0,5 % of gross emoluments)" g.company.payroll id
          (fun x => divR .down (50 * pos x) BP) (event := "payroll") (level := .central) (statute := sdlStatute)]
      else
        (g.household.adults.zipIdx.filter (fun (a, i) => a.wages > 0 && !sdlAdultExempt g i)).map fun (a, i) =>
          charge .payroll "Skills Development Levy (0,5 % of gross emoluments)" a.wages id
            (fun x => divR .down (50 * pos x) BP) (event := s!"adult {i + 1}")
            (level := .central) (bearer := .employer) (statute := sdlStatute) }

def sdlT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
def sdlTBelow : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 200000, turnover := 799999 } }
def sdlTAt : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 200000, turnover := 800000 } }
def sdlJ (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((sdl.run [] sdlT []).map (·.due)) == [5000]
#guard ((sdl.run [] sdlTBelow []).map (·.due)) == []
#guard ((sdl.run [] sdlTAt []).map (·.due)) == [1000]
#guard ((sdl.run [] (sdlJ "{\"id\":\"h1\",\"household\":{\"id\":\"h1\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":799999}]}}") []).map (·.due)) == []
#guard ((sdl.run [] (sdlJ "{\"id\":\"h2\",\"household\":{\"id\":\"h2\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":800000}]}}") []).map (·.due)) == [1000]
#guard ((sdl.run [] (sdlJ "{\"id\":\"h3\",\"household\":{\"id\":\"h3\",\"adults\":[{\"age\":40,\"wages\":200000}]}}") []).map (·.due)) == [1000]
#guard ((sdl.run [] (sdlJ "{\"id\":\"h4\",\"household\":{\"id\":\"h4\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":500000},{\"age\":38,\"wages\":200000,\"employerTurnover\":1000000}]}}") []).map (fun c => (c.event, c.due))) == [("adult 2", 1000)]
#guard ((sdl.run [] (sdlJ "{\"id\":\"c_pub\",\"entity\":\"company\",\"company\":{\"payroll\":1000000,\"turnover\":5000000,\"sector\":\"public\"}}") []).map (·.due)) == []
#guard ((sdl.run [] (sdlJ "{\"id\":\"c_pbo\",\"entity\":\"company\",\"company\":{\"payroll\":1000000,\"turnover\":5000000,\"sector\":\"pbo\"}}") []).map (·.due)) == []
#guard ((sdl.run [] (sdlJ "{\"id\":\"c_gen\",\"entity\":\"company\",\"company\":{\"payroll\":1000000,\"turnover\":5000000,\"sector\":\"general\"}}") []).map (·.due)) == [5000]
#guard ((sdl.run [] (sdlJ "{\"id\":\"h_pub\",\"household\":{\"id\":\"h_pub\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":5000000,\"employerSector\":\"public\"}]}}") []).map (·.due)) == []
#guard ((sdl.run [] (sdlJ "{\"id\":\"h_pbo\",\"household\":{\"id\":\"h_pbo\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":5000000,\"employerSector\":\"charity\"}]}}") []).map (·.due)) == []
#guard ((sdl.run [] (sdlJ "{\"id\":\"h_ret\",\"household\":{\"id\":\"h_ret\",\"adults\":[{\"age\":40,\"wages\":200000,\"employerTurnover\":5000000,\"employerSector\":\"retail\"}]}}") []).map (·.due)) == [1000]

def nhima : Family :=
  zmPayrollCapFamily .sscEmployer "National Health Insurance contribution, employer share (1 % of basic salary)" 100 (-1) "National Health Insurance Act No. 2 of 2018; National Health Insurance (General) Regulations, S.I. No. 63 of 2019, reg. 9 (read: contribution 'at the rates set out in the Third Schedule'; the Third Schedule page is missing from the only copies reached, both truncated at 1 MiB); rate from NHIMA 'Registration steps' quoting the Third Schedule (copy of 2021-09-18, 'Basic Pay 1% Employee Contribution 1% Employer Contribution'); official secondary" (level := .social)

def nhimaT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((nhima.run [] nhimaT []).map (·.due)) == [10000]

def socialNotes (_ : CanonGlobal) : List String :=
  ["Skills Development Levy Act No. 46 of 2016 s. 6 (1) (a)-(c) (Act 13/2017 s. 2): < K800 000 annual turnover exemption (s. 6 (1) (b)) and public-service/local-authority/approved-PBO exemptions (s. 6 (1) (a), (c)) modelled via company.turnover/sector/flags, entityKind, and adult.employerTurnover/employerSector (2025 & 2026); discretionary Ministerial SI exemptions under s. 6 (2) not separately flagged"]

end ZmGlobal
