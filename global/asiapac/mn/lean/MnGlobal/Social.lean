import MnGlobal.Pit

/-!
# Mongolia 2025 & 2026: employer social insurance (2200) and work/hired-service contracts (SIGL 7.4.10)

Official primary sources:
* Social Insurance General Law (Нийгмийн даатгалын ерөнхий хууль, revised 2023-07-07, effective 2024-01-01;
  https://legalinfo.mn/mn/detail?lawId=16760148379551):
  - Pre-2027 text in force for 2025 and 2026 verified from archived official page (copy of 2025-08-09,
    SHA-256 `0a70cc84d9bea6ee24416a56f66b554f1f3db0da9e6bb7341aea474a49a3c032`) and `mongolia-law.git` commit
    `fde23fa3066192315c2731e3d7d18e811278688c` (`7.md`, `18.md`, `19.md`,
    `21.md`, `47.md`, showing all 2026-07-02 amendments to arts. 7.11-7.13, 18.1, 19.4-19.6 take effect
    2027-01-01 or 2028-01-01 only):
  - **art. 7.2.1** (employment contract): compulsory 6.1.1-6.1.4; employer SI 10.5 % (lowest injury class 0.5 %)
    plus 2 % HI = 12.5 % (uncapped pre-2027; 13.5-14.5 % in higher injury classes).
  - **art. 7.4 & 7.4.10** (Civil Code arts. 343, 359 work, hired-service and equivalent contracts): compulsory
    **6.1.1 pension** (8.5 % employer, 8.5 % insured) and **6.1.2 benefit** (1.0 % employer, 0.8 % insured)
    under **art. 18.1** on **art. 19.1.2** contract remuneration (total SI: **9.3 % insured**, **9.5 % employer**;
    exempt from 6.1.3 unemployment and 6.1.4 industrial injury).
  - **art. 19.4** (pre-2027 wording in force 2025 & 2026): insured person monthly ceiling = **10 x monthly
    minimum wage** across compulsory insurable income; no employer ceiling in 2025 or 2026.
  - **art. 21.1**: employer/payer withholds insured share and remits with employer share monthly.
* Monthly minimum wage (General Authority for Social Insurance `ndaatgal.mn`):
  - Jan-Mar 2025: **660,000 MNT/mo** (10x cap = 6,600,000 MNT/mo; `ndaatgal.mn` post 14188, 2025-02-18).
  - Apr-Dec 2025: **792,000 MNT/mo** (10x cap = 7,920,000 MNT/mo; Tripartite National Committee Res. No. 03
    of 2024-10-07, `ndaatgal.mn` posts 14668 of 2025-03-28 and 15237 of 2025-04-21).
  - Jan-Dec 2026: **792,000 MNT/mo** (10x cap = 7,920,000 MNT/mo; `ndaatgal.mn` posts 18455 of 2026-01-06 and
    18538 of 2026-01-12).
* Health Insurance Law (Эрүүл мэндийн даатгалын тухай хууль, 2015, https://legalinfo.mn/mn/detail?lawId=10922;
  copy of 2025-03-26 SHA-256 `56a99595e0aab1b543a167e452fae9a87036efb8a6f1da5e4716d6eaf49231f9`):
  - **art. 6.1.1**: covers SIGL arts. 7.2, 7.3, **7.4**, 7.5, 7.6 workers; **arts. 8.1.1, 8.2.1, 8.3.1**:
    equal employer and insured rates on monthly remuneration, uncapped.
  - 2025: Government Resolution No. 02 of 2025-01-02 (`lawId=17355469261271`, copy of 2026-10-19): 4 % total
    (**2 % employer, 2 % insured**).
  - 2026: Government Resolution No. 01 of 2026-01-07 (`https://emd.gov.mn/legals/886`, official PDF
    SHA-256 `8914fc0540f4b5a5e89833beafe8d65e4c48fa5965dac27ecf5a1e5f2da8cd1d`): 4 % total (**2 % employer,
    2 % insured**), effective 2026-01-01.
* Law on Personal Income Tax (2019, `lawId=14410`; `mongolia-law.git` commit `fde23fa30661`, copy of 2025-06-25):
  - **art. 7.1.6**: remuneration for work/duties performed under a contract with a legal entity or individual
    other than the main employer.
  - **art. 14.1**: taxable income = art. 7.1 remuneration less compulsory health and social insurance paid.
  - **art. 21.1** (2025 & 2026): progressive 10 % / 15 % / 20 % schedule (thresholds 120m / 180m) on combined
    art. 14 taxable income.
  - **art. 23.1**: annual tax credit applies to arts. 7.1.1-7.1.5 and 7.1.7 only (art. 7.1.6 excluded).
-/

namespace MnGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        if g.company.payroll > 0 then
          [charge .sscEmployer "Нийгмийн даатгал ба ЭМД (employer 12.5 %)" g.company.payroll pos
            (fun b => divR .down (1250 * b) BP) (event := "payroll") (level := .social) (bearer := .entity)
            (statute := "SIGL (2023) arts. 18.1, 19.1 (pre-2027 lowest-risk 10.5 % uncapped); Health Insurance Law (2015) arts. 8.1.1, 8.2.1, 8.3.1; Gov. Res. 02/2025 & 01/2026 (2 % uncapped)")]
        else []
      else
        ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
          charge .sscEmployer "Нийгмийн даатгал (employer 12.5 %)" a.wages pos (fun b => divR .down (1250 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Insurance General Law (2023) art. 18-19; Health Insurance Law art. 8.1.1 (10.5 % SI + 2 % HI)")) }

/-- Official monthly minimum wage (MNT): Jan-Mar 2025 = 660,000; Apr 2025-Dec 2026 = 792,000. -/
def minWageForMonth (year : Nat) (m : Nat) : Int :=
  if year ≤ 2025 && m < 3 then 660000 else 792000

/-- Equal monthly allocation matching `TaxKernel.perPeriod 12`. -/
def monthShare (annual : Int) (m : Nat) : Int :=
  let a := pos annual
  a / 12 + if m < (a % 12).toNat then 1 else 0

/-- Insured person compulsory SI on SIGL art. 7.4.10 work/service contract remuneration (8.5 % pension + 0.8 %
benefit = 9.3 %), stacked on top of `wages` against the pre-2027 art. 19.4 monthly ceiling (10 x min wage). -/
def workSvcEmpSi (year : Nat) (wages svc : Int) : Int :=
  let w := pos wages
  let s := pos svc
  (List.range 12).foldl (fun acc m =>
    let cap := 10 * minWageForMonth year m
    let wm := monthShare w m
    let sm := monthShare s m
    let rem := pos (cap - wm)
    acc + divR .down (930 * min sm rem) BP) 0

/-- Insured person compulsory HI on SIGL art. 7.4.10 / HI Law art. 6.1.1 remuneration (2 %, uncapped). -/
def workSvcEmpHi (svc : Int) : Int :=
  perPeriod 12 (fun m => divR .down (200 * pos m) BP) (pos svc)

/-- Employer compulsory SI on SIGL art. 7.4.10 remuneration (8.5 % pension + 1.0 % benefit = 9.5 %, uncapped pre-2027). -/
def workSvcErSi (svc : Int) : Int :=
  divR .down (950 * pos svc) BP

/-- Employer compulsory HI on SIGL art. 7.4.10 / HI Law art. 6.1.1 remuneration (2 %, uncapped). -/
def workSvcErHi (svc : Int) : Int :=
  divR .down (200 * pos svc) BP

def workSvcCharges (year : Nat) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let domSvcs := g.incomes.filter fun i => i.kind == .services && !i.foreign && i.amount > 0
  if domSvcs.isEmpty then [] else
  let hiRes := if year ≤ 2025 then "Gov. Res. No. 02 (2025-01-02)" else "Gov. Res. No. 01 (2026-01-07)"
  let persons := (domSvcs.map (·.person)).eraseDups
  persons.flatMap fun p =>
    let svc := isum ((domSvcs.filter fun i => i.person == p).map (·.amount))
    let w := (g.household.adults.getD p default).wages
    let empSi := workSvcEmpSi year w svc
    let empHi := workSvcEmpHi svc
    let erSi := workSvcErSi svc
    let erHi := workSvcErHi svc
    let tiWage := pos (w - MnTax.employeeSocial w)
    let tiSvc := pos (svc - empSi - empHi)
    let pitDue := MnTax.sched.tax Rule.unitDown (tiWage + tiSvc) - MnTax.sched.tax Rule.unitDown tiWage
    let ev := s!"adult {p + 1}"
    (if empSi > 0 then [flatCharge .sscEmployee "Нийгмийн даатгал — ажил гүйцэтгэх гэрээ (insured SI 9.3 %)" empSi
        (event := ev) (level := .social) (bearer := .entity) (base := svc)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 7.4.10, 18.1, 19.1.2, 19.4 (pre-2027 10x min-wage monthly cap)")] else [])
    ++ (if empHi > 0 then [flatCharge .sscEmployee "Эрүүл мэндийн даатгал — ажил гүйцэтгэх гэрээ (insured HI 2 %)" empHi
        (event := ev) (level := .social) (bearer := .entity) (base := svc)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if erSi > 0 then [flatCharge .sscEmployer "Нийгмийн даатгал — ажил гүйцэтгэх гэрээ (employer SI 9.5 %)" erSi
        (event := ev) (level := .social) (bearer := .employer) (base := svc)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 7.4.10, 18.1, 19.1.2, 21.1 (8.5 % pension + 1.0 % benefit, uncapped pre-2027)")] else [])
    ++ (if erHi > 0 then [flatCharge .sscEmployer "Эрүүл мэндийн даатгал — ажил гүйцэтгэх гэрээ (employer HI 2 %)" erHi
        (event := ev) (level := .social) (bearer := .employer) (base := svc)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1, 8.3.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if pitDue > 0 then [flatCharge .pit "ХХОАТ — ажил гүйцэтгэх гэрээ (PIT 10/15/20 %)" pitDue
        (event := ev) (level := .central) (bearer := .entity) (base := tiSvc)
        (statute := "PIT law (2019) arts. 7.1.6, 14.1, 21.1 (10/15/20 % on remuneration less compulsory SI/HI; art. 23.1 credit not granted on art. 7.1.6)")] else [])

def workServiceFam (year : Nat) : Family :=
  { name := "1100/2100/2200 work and hired-service contracts (SIGL 7.4.10, PIT 7.1.6)",
    covers := [.pit, .sscEmployee, .sscEmployer],
    run := fun _ g _ => workSvcCharges year g }

def families : List Family := [fam0, workServiceFam 2025]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then
    (if g.company.payroll > 0 then
      ["employer social insurance on company.payroll (SIGL art. 18.1-18.2, HI Law art. 8.1.1): modelled at lowest occupational accident risk class 0.5 % (10.5 % SI + 2 % HI = 12.5 %, uncapped pre-2027); higher-risk workplaces pay 1.5 % or 2.5 % accident insurance (13.5 % or 14.5 % total)"] else [])
  else
  (if g.incomes.any (fun i => i.kind == .services && !i.foreign && i.amount > 0) then
    ["work/service contract (incomes kind=services): modelled as Civil Code arts. 343/359 work or hired-service contract (SIGL art. 7.4.10/19.1.2: 9.3 % insured SI capped at 10x monthly min wage, 9.5 % employer SI uncapped; HI Law art. 6.1.1: 2 % + 2 %; PIT art. 7.1.6/14.1/21.1); board members (SIGL 7.3.1), working pensioners (7.3.4/7.6), secondary labor contracts (7.5.1), and independent art. 8.1 business activity (use selfEmployment) require explicit status facts"] else [])
  ++ (if g.incomes.any (fun i => i.kind == .services && i.foreign && i.amount > 0) then
    ["foreign-source service income (incomes kind=services, foreign=true): domestic SIGL art. 7.4.10 withholding not applied; foreign art. 7.1.6 vs art. 8.1 classification requires contract/payer facts"] else [])

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [125000]
#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, company := { payroll := 100000000 } } []).map (·.due) == [12500000]
#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, company := { payroll := 0 } } []).length == 0
-- Below cap (50m, wages=0): identical in 2025 & 2026
#guard (workSvcCharges 2025 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000 }] }).map (·.due) == [4649996, 999996, 4750000, 1000000, 4435000]
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000 }] }).map (·.due) == [4649996, 999996, 4750000, 1000000, 4435000]
-- Mid-cap (90m = 7.5m/mo, wages=0): 2025 Q1 capped at 6.6m/mo (empSi=8,118,900), 2026 uncapped (empSi=8,370,000)
#guard workSvcEmpSi 2025 0 90000000 == 8118900
#guard workSvcEmpSi 2026 0 90000000 == 8370000
-- Above cap (120m = 10m/mo, wages=0): 2025 empSi=8,470,440 (91.08m), 2026 empSi=8,838,720 (95.04m); HI & employer SI uncapped
#guard workSvcEmpSi 2025 0 120000000 == 8470440
#guard workSvcEmpSi 2026 0 120000000 == 8838720
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 120000000 }] }).map (·.due) == [8838720, 2400000, 11400000, 2400000, 10876128]
-- Stacked on wages above cap (wages=96m, services=60m): empSi=0 (cap used by wages), HI+employer SI+stacked 15 % PIT remain ON
#guard workSvcEmpSi 2026 96000000 60000000 == 0
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 96000000 }] }, incomes := [{ kind := .services, amount := 60000000 }] }).map (·.due) == [1200000, 5700000, 1200000, 7072560]

end MnGlobal.Social
