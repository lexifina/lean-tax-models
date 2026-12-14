import MnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Mongolia 2025 & 2026: employer social contributions (2200), director/board fees (SIGL 7.3.1, PIT 7.1.4),
secondary/foreign wages (SIGL 7.5.1, PIT 7.1.1) and work/hired-service contracts (SIGL 7.4.10, PIT 7.1.6)

Grade A. Official primary sources:
* Social Insurance General Law (Нийгмийн даатгалын ерөнхий хууль, 2023-07-07, effective 2024-01-01 under
  art. 47.1; official URL https://legalinfo.mn/mn/detail?lawId=16760148379551):
  - Pre-2027 text in force for 2025 and 2026 verified from archived official page (an archived copy 2025-08-09,
    SHA-256 `0a70cc84d9bea6ee24416a56f66b554f1f3db0da9e6bb7341aea474a49a3c032`) and `mongolia-law.git` commit
    `fde23fa3066192315c2731e3d7d18e811278688c` (`law/2023/16760148379551/zuil-6.md`, `7.md`, `18.md`, `19.md`,
    `21.md`, `47.md`, showing all 2026-07-02 amendments to arts. 7.11-7.13, 18.1, 19.4-19.6 take effect
    2027-01-01 or 2028-01-01 only):
  - **art. 7.2.1** (employment contract): compulsory 6.1.1-6.1.4; employer SI 10.5 % (lowest injury class 0.5 %)
    plus 2 % HI = 12.5 % (uncapped pre-2027; 13.5-14.5 % in higher injury classes).
  - **art. 7.3 & 7.3.1** (board of directors member, "төлөөлөн удирдах зөвлөлийн гишүүн"): compulsory
    **6.1.1 pension** (8.5 % employer, 8.5 % insured), **6.1.2 benefit** (1.0 % employer, 0.8 % insured), and
    **6.1.4 occupational injury** (0.5 % employer lowest risk class pre-2027, 0 % insured; exempt from 6.1.3
    unemployment) -> total SI **9.3 % insured** (capped at 10x monthly min wage), **10.0 % employer** (uncapped).
  - **art. 7.4 & 7.4.10** (Civil Code arts. 343, 359 work, hired-service and equivalent contracts): compulsory
    **6.1.1 pension** (8.5 % employer, 8.5 % insured) and **6.1.2 benefit** (1.0 % employer, 0.8 % insured)
    under **art. 18.1** on **art. 19.1.2** contract remuneration (total SI: **9.3 % insured**, **9.5 % employer**;
    exempt from 6.1.3 unemployment and 6.1.4 industrial injury).
  - **art. 7.5 & 7.5.1** (secondary concurrent employment contract under Labor Law art. 57): compulsory
    **6.1.1 pension** (8.5 % employer uncapped, 8.5 % insured capped at 10x monthly min wage).
  - **art. 19.4** (pre-2027 wording in force 2025 & 2026): insured person monthly ceiling = **10 x monthly
    minimum wage** across compulsory insurable income; no employer ceiling in 2025 or 2026.
* Monthly minimum wage (General Authority for Social Insurance `ndaatgal.mn`):
  - Jan-Mar 2025: **660,000 MNT/mo** (`ndaatgal.mn` post 14188, 2025-02-18).
  - Apr-Dec 2025: **792,000 MNT/mo** (Tripartite Res. No. 03 of 2024-10-07, `ndaatgal.mn` posts 14668, 15237).
  - Jan-Dec 2026: **792,000 MNT/mo** (`ndaatgal.mn` posts 18455 of 2026-01-06 and 18538 of 2026-01-12).
* Health Insurance Law (2015, https://legalinfo.mn/mn/detail?lawId=10922):
  - **art. 6.1.1**: covers SIGL arts. 7.2, **7.3**, **7.4**, **7.5**, 7.6 workers; 2 % insured + 2 % employer
    uncapped (Gov. Res. No. 02/2025 and No. 01/2026).
* Law on Personal Income Tax (2019, `lawId=14410`; `mongolia-law.git` commit `fde23fa30661`):
  - **art. 6.1**: worldwide taxation of Mongolian resident individuals.
  - **arts. 7.1.1, 7.1.4, 7.1.6, 14.1, 21.1, 23.1, 24.1-24.3**: employment/director fees (10/15/20 % with
    art. 23.1 credit), work/service contracts (10/15/20 %, no art. 23.1 credit), and ordinary FTC on foreign income.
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

/-- Insured person compulsory SI at `rateBp` (930 for SIGL 7.3.1/7.4.10; 850 for SIGL 7.5.1),
stacked on top of `priorBase` against the pre-2027 art. 19.4 monthly ceiling (10 x min wage). -/
def stackedEmpSi (year : Nat) (rateBp : Int) (priorBase amt : Int) : Int :=
  let w := pos priorBase
  let s := pos amt
  (List.range 12).foldl (fun acc m =>
    let cap := 10 * minWageForMonth year m
    let wm := monthShare w m
    let sm := monthShare s m
    let rem := pos (cap - wm)
    acc + divR .down (rateBp * min sm rem) BP) 0

def workSvcEmpSi (year : Nat) (priorBase amt : Int) : Int :=
  stackedEmpSi year 930 priorBase amt

/-- Insured person compulsory HI on SIGL art. 7.3 / 7.4 / 7.5 / HI Law art. 6.1.1 remuneration (2 %, uncapped). -/
def workSvcEmpHi (amt : Int) : Int :=
  perPeriod 12 (fun m => divR .down (200 * pos m) BP) (pos amt)

/-- Employer compulsory SI on SIGL art. 7.3.1 board/director remuneration (8.5 % + 1.0 % + 0.5 % = 10.0 %, uncapped pre-2027). -/
def dirErSi (amt : Int) : Int := divR .down (1000 * pos amt) BP

/-- Employer compulsory SI on SIGL art. 7.4.10 remuneration (8.5 % + 1.0 % = 9.5 %, uncapped pre-2027). -/
def workSvcErSi (svc : Int) : Int := divR .down (950 * pos svc) BP

/-- Employer compulsory SI on SIGL art. 7.5.1 secondary employment (8.5 % pension, uncapped pre-2027). -/
def secWageErSi (amt : Int) : Int := divR .down (850 * pos amt) BP

/-- Employer compulsory HI on SIGL art. 7.3 / 7.4 / 7.5 / HI Law art. 6.1.1 remuneration (2 %, uncapped). -/
def workSvcErHi (amt : Int) : Int := divR .down (200 * pos amt) BP

def isDirectorKind (s : String) : Bool := s == "director" || s == "directorFee" || s == "boardFee"

/-- L057 (reviewer D5 2026-12-12): the income kinds the work/service contribution rules select (SIGL art. 7.3–7.5);
was the raw `kind` String compared in the rules. `director` is any of `director`, `directorFee`, `boardFee`; every
other kind is `other` (not selected, as before). -/
inductive WorkKind where
  | wages | services | director | other (text : String)
  deriving Repr, BEq, Inhabited
def WorkKind.ofString (s : String) : WorkKind :=
  if s == "wages" then .wages else if s == "services" then .services else if isDirectorKind s then .director else .other s
-- provenance: regression (the typed reading selects the same input kinds as the text tests it replaces)
#guard ["wages", "services", "director", "directorFee", "boardFee", "other", "rent", ""].all fun s =>
  (WorkKind.ofString s == .wages) == (s == "wages") && (WorkKind.ofString s == .services) == (s == "services") &&
  (WorkKind.ofString s == .director) == isDirectorKind s

/-- Parsed raw income entry keeping the raw `kind` (so `"director"` is distinguished from `"other"`), as a `WorkKind`. -/
structure RawInc where
  kind : WorkKind
  amount : Int
  person : Nat
  foreign : Bool
  withheld : Int
  deriving Repr, Inhabited

def rawIncomesOf (g : CanonGlobal) : List RawInc :=
  let rawList := (TaxKernel.K.«incomes».arr g.raw).toList
  if !rawList.isEmpty then
    rawList.map fun j =>
      { kind := WorkKind.ofString (TaxKernel.K.«kind».str j),
        amount := TaxKernel.K.«amount».int j,
        person := (pos (TaxKernel.K.«person».int j)).toNat,
        foreign := TaxKernel.K.«foreign».bool j,
        withheld := pos (TaxKernel.K.«withheld».int j) }
  else
    g.incomes.map fun i =>
      { kind := WorkKind.ofString i.kind.name, amount := i.amount, person := i.person, foreign := i.foreign, withheld := pos i.withheld }

def workSvcCharges (year : Nat) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let rel := (rawIncomesOf g).filter fun i =>
    (i.kind == WorkKind.services || i.kind == WorkKind.director || i.kind == WorkKind.wages) && i.amount > 0
  if rel.isEmpty then [] else
  let hiRes := if year ≤ 2025 then "Gov. Res. No. 02 (2025-01-02)" else "Gov. Res. No. 01 (2026-01-07)"
  let persons := (rel.map (·.person)).eraseDups
  persons.flatMap fun p =>
    let pIncs := rel.filter fun i => i.person == p
    let domW := isum ((pIncs.filter fun i => i.kind == WorkKind.wages && !i.foreign).map (·.amount))
    let forW := isum ((pIncs.filter fun i => i.kind == WorkKind.wages && i.foreign).map (·.amount))
    let forWWht := isum ((pIncs.filter fun i => i.kind == WorkKind.wages && i.foreign).map (·.withheld))
    let domDir := isum ((pIncs.filter fun i => i.kind == WorkKind.director && !i.foreign).map (·.amount))
    let forDir := isum ((pIncs.filter fun i => i.kind == WorkKind.director && i.foreign).map (·.amount))
    let forDirWht := isum ((pIncs.filter fun i => i.kind == WorkKind.director && i.foreign).map (·.withheld))
    let domSvc := isum ((pIncs.filter fun i => i.kind == WorkKind.services && !i.foreign).map (·.amount))
    let forSvc := isum ((pIncs.filter fun i => i.kind == WorkKind.services && i.foreign).map (·.amount))
    let forSvcWht := isum ((pIncs.filter fun i => i.kind == WorkKind.services && i.foreign).map (·.withheld))
    let a := g.household.adults.getD p default
    let w := a.wages
    let priorOwnHi :=
      if year == 2026 && g.household.year == 2026 && (domW > 0 || domDir > 0 || domSvc > 0) then
        MnTax.ownAccountHealth g.household a ((TaxKernel.K.«adults».arr g.household.raw).getD p Lean.Json.null)
      else 0
    let ev := s!"adult {p + 1}"
    let tiWage := pos (w - MnTax.employeeSocial w year) -- PIT 14.1; SIGL 18.1/19.4, monthly minimum in this rule year.
    let net0 := if w > 0 then MnTax.netTaxAt tiWage else 0
    -- 1. Secondary domestic wages (SIGL 7.5.1: 8.5 % pension + HI 2 %, PIT 7.1.1 & 23.1)
    let empSiW := if domW > 0 then stackedEmpSi year 850 w domW else 0
    let empHiW := if domW > 0 then workSvcEmpHi domW else 0
    let erSiW := if domW > 0 then secWageErSi domW else 0
    let erHiW := if domW > 0 then workSvcErHi domW else 0
    let tiDomW := pos (domW - empSiW - empHiW)
    let tpA := tiWage + tiDomW
    let netA := if domW > 0 then MnTax.netTaxAt tpA else net0
    let pitDomW := pos (netA - net0)
    -- 2. Foreign wages (PIT 6.1, 7.1.1, 21.1, 23.1, 24.1-24.3 ordinary FTC)
    let tpB := tpA + forW
    let netB := if forW > 0 then MnTax.netTaxAt tpB else netA
    let pitForW := pos (netB - netA)
    let ftcForW := min forWWht pitForW
    -- 3. Domestic director (SIGL 7.3.1: 9.3 % insured SI / 10.0 % employer SI + HI 2 %/2 %, PIT 7.1.4 & 23.1)
    let empSiDir := if domDir > 0 then workSvcEmpSi year (w + domW) domDir else 0
    let empHiDir := if domDir > 0 then workSvcEmpHi domDir else 0
    let erSiDir := if domDir > 0 then dirErSi domDir else 0
    let erHiDir := if domDir > 0 then workSvcErHi domDir else 0
    let tiDomDir := pos (domDir - empSiDir - empHiDir)
    let tp1 := tpB + tiDomDir
    let net1 := if domDir > 0 then MnTax.netTaxAt tp1 else netB
    let pitDomDir := pos (net1 - netB)
    -- 4. Foreign director (PIT 6.1, 7.1.4, 21.1, 23.1, 24.1-24.3 ordinary FTC)
    let tp2 := tp1 + forDir
    let net2 := if forDir > 0 then MnTax.netTaxAt tp2 else net1
    let pitForDir := pos (net2 - net1)
    let ftcForDir := min forDirWht pitForDir
    -- 5. Domestic work/service contract (SIGL 7.4.10, HI 6.1.1, PIT 7.1.6; no art. 23.1 credit)
    let empSiSvc := if domSvc > 0 then workSvcEmpSi year (w + domW + domDir) domSvc else 0
    let empHiSvc := if domSvc > 0 then workSvcEmpHi domSvc else 0
    let erSiSvc := if domSvc > 0 then workSvcErSi domSvc else 0
    let erHiSvc := if domSvc > 0 then workSvcErHi domSvc else 0
    let tiDomSvc := pos (domSvc - empSiSvc - empHiSvc)
    let tp3 := tp2 + tiDomSvc
    let pitDomSvc := if tiDomSvc > 0 then MnTax.sched.tax Rule.unitDown tp3 - MnTax.sched.tax Rule.unitDown tp2 else 0
    -- 6. Foreign work/service contract (PIT 6.1, 7.1.6, 21.1, 24.1-24.3 ordinary FTC; no art. 23.1 credit)
    let tp4 := tp3 + forSvc
    let pitForSvc := if forSvc > 0 then MnTax.sched.tax Rule.unitDown tp4 - MnTax.sched.tax Rule.unitDown tp3 else 0
    let ftcForSvc := min forSvcWht pitForSvc
    -- Emit charges
    (if empSiW > 0 then [flatCharge .sscEmployee "Нийгмийн даатгал — зэрэгцсэн хөдөлмөрийн гэрээ (insured SI 8.5 %)" empSiW
        (event := ev) (level := .social) (bearer := .entity) (base := domW)
        (statute := "SIGL (2023) arts. 6.1.1, 7.5.1, 18.1, 19.4 (secondary employment 8.5 % pension SI, pre-2027 10x min-wage cap)")] else [])
    ++ (if empHiW > 0 then [flatCharge .sscEmployee "Эрүүл мэндийн даатгал — зэрэгцсэн хөдөлмөрийн гэрээ (insured HI 2 %)" empHiW
        (event := ev) (level := .social) (bearer := .entity) (base := domW)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if erSiW > 0 then [flatCharge .sscEmployer "Нийгмийн даатгал — зэрэгцсэн хөдөлмөрийн гэрээ (employer SI 8.5 %)" erSiW
        (event := ev) (level := .social) (bearer := .employer) (base := domW)
        (statute := "SIGL (2023) arts. 6.1.1, 7.5.1, 18.1 (secondary employment 8.5 % employer pension SI, uncapped pre-2027)")] else [])
    ++ (if erHiW > 0 then [flatCharge .sscEmployer "Эрүүл мэндийн даатгал — зэрэгцсэн хөдөлмөрийн гэрээ (employer HI 2 %)" erHiW
        (event := ev) (level := .social) (bearer := .employer) (base := domW)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1, 8.3.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if pitDomW > 0 then [flatCharge .pit "ХХОАТ — зэрэгцсэн хөдөлмөрийн орлого (PIT 10/15/20 %)" pitDomW
        (event := ev) (level := .central) (bearer := .entity) (base := tiDomW)
        (statute := "PIT law (2019) arts. 7.1.1, 14.1, 21.1, 23.1 (10/15/20 % on secondary wages less SI/HI, with art. 23.1 credit)")] else [])
    ++ (if pitForW > 0 then [flatCharge .pit "ХХОАТ — гадаадын хөдөлмөр эрхлэлтийн орлого (PIT 10/15/20 %)" pitForW
        (event := ev) (level := .central) (bearer := .entity) (base := forW)
        (statute := "PIT law (2019) arts. 6.1, 7.1.1, 21.1, 23.1 (worldwide 10/15/20 % PIT on foreign employment wages)")] else [])
    ++ (if ftcForW > 0 then [flatCharge .pit "ХХОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC — wages)" (-ftcForW)
        (event := ev) (level := .central) (bearer := .entity) (base := forWWht)
        (statute := "PIT law (2019) arts. 24.1-24.3; CIT law art. 23 (ordinary FTC capped at MN PIT due)")] else [])
    ++ (if empSiDir > 0 then [flatCharge .sscEmployee "Нийгмийн даатгал — ТУЗ-ийн гишүүн (insured SI 9.3 %)" empSiDir
        (event := ev) (level := .social) (bearer := .entity) (base := domDir)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 7.3.1, 18.1, 19.4 (board member 9.3 % insured SI, pre-2027 10x min-wage monthly cap)")] else [])
    ++ (if empHiDir > 0 then [flatCharge .sscEmployee "Эрүүл мэндийн даатгал — ТУЗ-ийн гишүүн (insured HI 2 %)" empHiDir
        (event := ev) (level := .social) (bearer := .entity) (base := domDir)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if erSiDir > 0 then [flatCharge .sscEmployer "Нийгмийн даатгал — ТУЗ-ийн гишүүн (employer SI 10.0 %)" erSiDir
        (event := ev) (level := .social) (bearer := .employer) (base := domDir)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 6.1.4, 7.3.1, 18.1 (8.5 % pension + 1.0 % benefit + 0.5 % injury, uncapped pre-2027)")] else [])
    ++ (if erHiDir > 0 then [flatCharge .sscEmployer "Эрүүл мэндийн даатгал — ТУЗ-ийн гишүүн (employer HI 2 %)" erHiDir
        (event := ev) (level := .social) (bearer := .employer) (base := domDir)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1, 8.3.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if pitDomDir > 0 then [flatCharge .pit "ХХОАТ — ТУЗ-ийн гишүүний урамшуулал (PIT 10/15/20 %)" pitDomDir
        (event := ev) (level := .central) (bearer := .entity) (base := tiDomDir)
        (statute := "PIT law (2019) arts. 7.1.4, 14.1, 21.1, 23.1 (10/15/20 % on board fees less compulsory SI/HI, with art. 23.1 credit)")] else [])
    ++ (if pitForDir > 0 then [flatCharge .pit "ХХОАТ — гадаадын ТУЗ-ийн гишүүний урамшуулал (PIT 10/15/20 %)" pitForDir
        (event := ev) (level := .central) (bearer := .entity) (base := forDir)
        (statute := "PIT law (2019) arts. 6.1, 7.1.4, 21.1, 23.1 (worldwide 10/15/20 % PIT on foreign director fees)")] else [])
    ++ (if ftcForDir > 0 then [flatCharge .pit "ХХОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC — director)" (-ftcForDir)
        (event := ev) (level := .central) (bearer := .entity) (base := forDirWht)
        (statute := "PIT law (2019) arts. 24.1-24.3; CIT law art. 23 (ordinary FTC capped at MN PIT due)")] else [])
    ++ (if empSiSvc > 0 then [flatCharge .sscEmployee "Нийгмийн даатгал — ажил гүйцэтгэх гэрээ (insured SI 9.3 %)" empSiSvc
        (event := ev) (level := .social) (bearer := .entity) (base := domSvc)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 7.4.10, 18.1, 19.1.2, 19.4 (pre-2027 10x min-wage monthly cap)")] else [])
    ++ (if empHiSvc > 0 then [flatCharge .sscEmployee "Эрүүл мэндийн даатгал — ажил гүйцэтгэх гэрээ (insured HI 2 %)" empHiSvc
        (event := ev) (level := .social) (bearer := .entity) (base := domSvc)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if erSiSvc > 0 then [flatCharge .sscEmployer "Нийгмийн даатгал — ажил гүйцэтгэх гэрээ (employer SI 9.5 %)" erSiSvc
        (event := ev) (level := .social) (bearer := .employer) (base := domSvc)
        (statute := "SIGL (2023) arts. 6.1.1, 6.1.2, 7.4.10, 18.1, 19.1.2, 21.1 (8.5 % pension + 1.0 % benefit, uncapped pre-2027)")] else [])
    ++ (if erHiSvc > 0 then [flatCharge .sscEmployer "Эрүүл мэндийн даатгал — ажил гүйцэтгэх гэрээ (employer HI 2 %)" erHiSvc
        (event := ev) (level := .social) (bearer := .employer) (base := domSvc)
        (statute := s!"Health Insurance Law (2015) arts. 6.1.1, 8.1.1, 8.2.1, 8.3.1; {hiRes} (2 % uncapped)")] else [])
    ++ (if pitDomSvc > 0 then [flatCharge .pit "ХХОАТ — ажил гүйцэтгэх гэрээ (PIT 10/15/20 %)" pitDomSvc
        (event := ev) (level := .central) (bearer := .entity) (base := tiDomSvc)
        (statute := "PIT law (2019) arts. 7.1.6, 14.1, 21.1 (10/15/20 % on remuneration less compulsory SI/HI; art. 23.1 credit not granted on art. 7.1.6)")] else [])
    ++ (if pitForSvc > 0 then [flatCharge .pit "ХХОАТ — гадаадын ажил гүйцэтгэх гэрээ (PIT 10/15/20 %)" pitForSvc
        (event := ev) (level := .central) (bearer := .entity) (base := forSvc)
        (statute := "PIT law (2019) arts. 6.1, 7.1.6, 21.1 (worldwide 10/15/20 % PIT on foreign service contract remuneration; no art. 23.1 credit)")] else [])
    ++ (if ftcForSvc > 0 then [flatCharge .pit "ХХОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC — services)" (-ftcForSvc)
        (event := ev) (level := .central) (bearer := .entity) (base := forSvcWht)
        (statute := "PIT law (2019) arts. 24.1-24.3; CIT law art. 23 (ordinary FTC capped at MN PIT due)")] else [])
    ++ (if priorOwnHi > 0 then [flatCharge .sscEmployee "Эрүүл мэндийн даатгал — 6.1.1 давхардал хасалт (Art. 6.1.1 HI supersedes flat HI)" (-priorOwnHi)
        (event := ev) (level := .social) (bearer := .entity) (base := 0)
        (statute := "Health Insurance Law (2015, lawId 10922) arts. 6.1.1, 6.1.12 (person covered by 6.1.1 remuneration HI does not also pay flat 6.1.2/6.1.12 HI)")] else [])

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
  let ri := rawIncomesOf g
  (if ri.any (fun i => i.kind == WorkKind.services && !i.foreign && i.amount > 0) then
    ["work/service contract (incomes kind=services): modelled as Civil Code arts. 343/359 work or hired-service contract (SIGL art. 7.4.10/19.1.2: 9.3 % insured SI capped at 10x monthly min wage, 9.5 % employer SI uncapped; HI Law art. 6.1.1: 2 % + 2 %; PIT art. 7.1.6/14.1/21.1); working pensioners (7.3.4/7.6) and independent art. 8.1 business activity (use selfEmployment) require explicit status facts"] else [])
  ++ (if ri.any (fun i => i.kind == WorkKind.services && i.foreign && i.amount > 0) then
    ["foreign-source service income (incomes kind=services, foreign=true): taxed worldwide under PIT arts. 6.1, 7.1.6, 21.1 (stacked 10/15/20 %, ordinary FTC arts. 24.1-24.3); domestic SIGL/HI withholding not applied; independent art. 8.1 business activity (10 % flat) or foreign social security deductions require contract facts"] else [])
  ++ (if ri.any (fun i => i.kind == WorkKind.director && !i.foreign && i.amount > 0) then
    ["domestic director/board fees (incomes kind=director): modelled under SIGL art. 7.3.1 (9.3 % insured SI capped at 10x monthly min wage; 10.0 % employer SI at lowest 0.5 % injury class uncapped), HI Law art. 6.1.1 (2 % + 2 %), and PIT arts. 7.1.4, 14.1, 21.1, 23.1; higher occupational injury risk classes (1.5 %/2.5 %) not separated"] else [])
  ++ (if ri.any (fun i => i.kind == WorkKind.director && i.foreign && i.amount > 0) then
    ["foreign director/board fees (incomes kind=director, foreign=true): taxed worldwide under PIT arts. 6.1, 7.1.4, 21.1, 23.1 with ordinary FTC (arts. 24.1-24.3); domestic SIGL/HI withholding not applied"] else [])
  ++ (if ri.any (fun i => i.kind == WorkKind.wages && i.foreign && i.amount > 0) then
    ["foreign employment wages (incomes kind=wages, foreign=true): taxed worldwide under PIT arts. 6.1, 7.1.1, 21.1, 23.1 with ordinary FTC (arts. 24.1-24.3); SIGL art. 7.3.3 foreign-employment SI rates (set by National Council) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [125000]
#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, company := { payroll := 100000000 } } []).map (·.due) == [12500000]
#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, company := { payroll := 0 } } []).length == 0
-- Below cap (50m, wages=0): identical in 2025 & 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (workSvcCharges 2025 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000 }] }).map (·.due) == [4649996, 999996, 4750000, 1000000, 4435000]
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000 }] }).map (·.due) == [4649996, 999996, 4750000, 1000000, 4435000]
-- Mid-cap (90m = 7.5m/mo, wages=0): 2025 Q1 capped at 6.6m/mo (empSi=8,118,900), 2026 uncapped (empSi=8,370,000)
#guard workSvcEmpSi 2025 0 90000000 == 8118900
#guard workSvcEmpSi 2026 0 90000000 == 8370000
-- Above cap (120m = 10m/mo, wages=0): 2025 empSi=8,470,440 (91.08m), 2026 empSi=8,838,720 (95.04m); HI & employer SI uncapped
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard workSvcEmpSi 2025 0 120000000 == 8470440
#guard workSvcEmpSi 2026 0 120000000 == 8838720
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 120000000 }] }).map (·.due) == [8838720, 2400000, 11400000, 2400000, 10876128]
-- Stacked on wages above cap (wages=96m, services=60m): empSi=0 (cap used by wages), HI+employer SI+stacked 15 % PIT remain ON
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard workSvcEmpSi 2026 96000000 60000000 == 0
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 96000000 }] }, incomes := [{ kind := .services, amount := 60000000 }] }).map (·.due) == [1200000, 5700000, 1200000, 7072560]
-- Domestic director fee via raw incomes JSON (12m, wages=0): empSi=1,116,000, empHi=240,000, erSi=1,200,000 (10 %), erHi=240,000, ti=10,644,000, credit=216,000 -> pit=848,400
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, raw := (Lean.Json.parse "{\"incomes\":[{\"kind\":\"director\",\"amount\":12000000}]}").toOption.getD Lean.Json.null }).map (·.due) == [1116000, 240000, 1200000, 240000, 848400]
-- Foreign director fee (50m, wages=0, withheld=3m): pit=5,000,000, ftc=-3,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, raw := (Lean.Json.parse "{\"incomes\":[{\"kind\":\"director\",\"amount\":50000000,\"foreign\":true,\"withheld\":3000000}]}").toOption.getD Lean.Json.null }).map (·.due) == [5000000, -3000000]
-- Foreign service income (50m, wages=0, withheld=2m): pit=5,000,000, ftc=-2,000,000
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000, foreign := true, withheld := 2000000 }] }).map (·.due) == [5000000, -2000000]
-- Foreign wages via incomes array (50m, withheld=2m): pit=5,000,000, ftc=-2,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", adults := [{ wages := 0 }] }, incomes := [{ kind := .wages, amount := 50000000, foreign := true, withheld := 2000000 }] }).map (·.due) == [5000000, -2000000]

-- 2026 domestic services with wages=0: Art. 6.1.1 HI supersedes flat Art. 6.1.12 HI (-190,080 offset)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (workSvcCharges 2026 { id := "t", household := { id := "t", year := 2026, adults := [{ wages := 0 }] }, incomes := [{ kind := .services, amount := 50000000 }] }).map (·.due) == [4649996, 999996, 4750000, 1000000, 4435000, -190080]

/- PwC Mongolia, corporate other taxes (last reviewed 08 Jun 2026): "the increase in the minimum wage from MNT 660,000
to MNT 792,000" (after 1 April 2025); employer "2% for health ... Employer contributions are not capped". -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Mongolia, 2026)
#guard minWageForMonth 2026 0 = 792000 ∧ minWageForMonth 2026 11 = 792000 ∧ workSvcErHi 1000000 = 20000 ∧ workSvcErHi 100000000 = 2000000

end MnGlobal.Social
