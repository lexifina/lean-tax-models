import CgGlobal.Y2026.Model

/-!
Republic of the Congo, national salary income, 2025 and 2026.
LF2016/LFR2016 CGI95: "1% ...n'excédant pas464000FCFA";
"10% ...464001et1000000"; "25% ...1000001et3000000";
"40% ...au-dessus de3000000". The rate amendment does not resolve every
collection provision; the existing collection floor is preserved. LF2014 CGI38(7), preserved by LF2020, exempts
"Les pensions de retraite"; LF2026 CGI114A(d) likewise exempts
"les pensions de retraite". The contract pension field represents
retirement pensions; other pension categories are not classified here.
Official URLs, hashes, years and conditions:,
SOURCES.json and AMENDMENT_READS.json. Existing2026 scale is preserved.
-/
namespace CgGlobal.Salary
open TaxKernel TaxKernel.Global

def schedule25 : Schedule :=
  Schedule.ofList [(0, 100), (464000, 1000), (1000000, 2500), (3000000, 4000)]

def perPart25 (q : Int) : Int := schedule25.tax Rule.unitDown q

def assessed25 (n2 r : Int) : Int :=
  let r := toMultiple .down 1000 r
  if r < CgTax.floorGlobal then 0 else quotient perPart25 n2 r


/-- CAMU Décret2024-133 Article2: "2,27% des pensions vieillesse et/ou d'invalidité";
    this contract pension is retirement pension. Source/conditions: owners/CG/PENSION_HEALTH.md. -/
def pensionHealth (c : Canon) : Int :=
  sumInts (c.adults.map fun a => CgTax.pct 227 (pos a.pension))

def pensionHealthNote : String :=
  " | CAMU Décret2024-133 Article2:2,27% des pensions vieillesse et/ou d'invalidité; retirement pension input; LF2025 Article9/LF2026 Article5; owners/CG/CAMU_SOURCES.json"

/-- CGI116D(1), national2026: justified studies before age25, no distinct income.
    The extra child flag asserts all statutory dependent/proof conditions.
    It is an extended-age exception; ordinary minor children need no new flag. -/
def studentDependents26 (c : Canon) : Nat :=
  ((arrField c.raw "children").toList.filter fun j =>
    let age := natField j "age"
    21 <= age && age < 25 && boolField j "cgItsStudentDependent").length

/-- CGI116C(2)/D: "une part pour l'enfant infirme majeur au lieu d'une demi-part".
    This flag asserts the actual adult-infirm dependent class, not generic disability. -/
def adultInfirmDependents26 (c : Canon) : Nat :=
  ((arrField c.raw "children").toList.filter fun j =>
    boolField j "cgItsAdultInfirmDependent").length

def additionalInfirmDependents26 (c : Canon) : Nat :=
  ((arrField c.raw "children").toList.filter fun j =>
    let age := natField j "age"
    age >= 21 && boolField j "cgItsAdultInfirmDependent" &&
      !(age < 25 && boolField j "cgItsStudentDependent")).length

def dependents26 (c : Canon) : Nat :=
  c.childrenUnder 21 + studentDependents26 c + additionalInfirmDependents26 c

def parts26 (married : Bool) (kids : Nat) (extraHalfParts : Int := 0) : Int :=
  min 13 (CgTax.halfParts married kids + extraHalfParts)

def salaryOut (c : Canon) (previous : Out) (person : Int → Int → CgTax.Person)
    (assess : Int → Int → Int) (note : String) (kidsOverride : Option Nat := none) (extraHalfParts : Int := 0) : Out :=
  let kids := kidsOverride.getD (c.childrenUnder 21)
  let ps := c.adults.map fun a => person a.wages 0
  let p1 := ps.headD { social := 0, taxable := 0 }
  let wifeSeparate := c.married && c.adults.length = 2 &&
    (match c.adults[1]? with | some a => a.wages > 0 && a.selfEmployment = 0 | none => false)
  let tax :=
    if c.married && c.adults.length = 2 then
      if wifeSeparate then
        assess (parts26 true kids extraHalfParts) p1.taxable +
          assess (parts26 true 0) (ps.getD 1 p1).taxable
      else assess (parts26 true kids extraHalfParts) (sumInts (ps.map (·.taxable)))
    else
      sumInts ((ps.zip (List.range ps.length)).map fun (p, i) =>
        assess (parts26 false (if i = 0 then kids else 0) (if i = 0 then extraHalfParts else 0)) p.taxable)
  { previous with
    incomeTax := tax
    employeeSocial := previous.employeeSocial + pensionHealth c
    detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))),
      Out.d "wifeAssessedSeparately" (if wifeSeparate then 1 else 0),
      Out.dStr "note" (note ++ (if pensionHealth c > 0 then pensionHealthNote else ""))] }

def out25 (c : Canon) : Out :=
  salaryOut c (CgTax.out c) CgTax.person assessed25
    "IRPP2025: CGI95(LF2016/LFR2016)1/10/25/40%, thresholds464000/1000000/3000000F; CGI89 rounding to1000F and CGI91 family quotient; retirement pensions exempt underCGI38(7)(LF2014, retainedLF2020); existing employee deductions and20% allowance preserved"


/-- CGI116A/116G(1): the first slice includes zero. An actual positive wage
    rounded to zero taxable income still pays 1200 FCFA per family part;
    no active wage gives no salary tax. Source: owners/CG/ITS_ZERO_SLICE.md. -/
def zeroSlice26 (n2 r : Int) (active : Bool) : Int :=
  if active && toMultiple .down 1000 r == 0 then divR .down (1200 * n2) 2 else 0

/-- National2026 CNSS pension branch. DGID Instruction0507,26March2026,
    CGI115 commentary p160: "1 200 000 FCFA le mois, soit14 400 000 FCFA l'année".
    CGI116: employee retirement share precedes "une déduction de20%".
    2025 commencement remains unread; source/conditions in
-/
def pensionCeiling26 : Int := 14400000

def cnssPension26 (w : Int) : Int :=
  CgTax.pct CgTax.cnssRate (min pensionCeiling26 (pos w))

def person26 (w pension : Int) : CgTax.Person :=
  let original := CgGlobal.Y2026.Pit.person26 w pension
  let oldCnss := CgTax.pct CgTax.cnssRate (pos w)
  let cnss := cnssPension26 w
  let net := pos (pos w + pos pension - cnss)
  { social := original.social - oldCnss + cnss,
    taxable := pos (net - CgTax.pct CgTax.deduction net) }

def cnssReduction26 (c : Canon) : Int :=
  sumInts (c.adults.map fun a =>
    CgTax.pct CgTax.cnssRate (pos a.wages) - cnssPension26 a.wages)

def zeroSliceAdjustment26 (c : Canon) : Int :=
  let kids := dependents26 c
  let extra : Int := adultInfirmDependents26 c
  let ps := c.adults.map fun a => person26 a.wages 0
  let p1 := ps.headD { social := 0, taxable := 0 }
  let active (i : Nat) : Bool := (c.adults.getD i {}).wages > 0
  let wifeSeparate := c.married && c.adults.length == 2 &&
    (match c.adults[1]? with | some a => a.wages > 0 && a.selfEmployment == 0 | none => false)
  if c.married && c.adults.length == 2 then
    if wifeSeparate then
      zeroSlice26 (parts26 true kids extra) p1.taxable (active 0) +
      zeroSlice26 (parts26 true 0) (ps.getD 1 p1).taxable (active 1)
    else zeroSlice26 (parts26 true kids extra) (sumInts (ps.map (·.taxable)))
      ((c.adults.map (·.wages)).any (· > 0))
  else sumInts ((ps.zip (List.range ps.length)).map fun (p, i) =>
    zeroSlice26 (parts26 false (if i == 0 then kids else 0) (if i == 0 then extra else 0)) p.taxable (active i))

def out26 (c : Canon) : Out :=
  let previous := CgGlobal.Y2026.Pit.out26 c
  let reduction := cnssReduction26 c
  let previous := { previous with
    employeeSocial := previous.employeeSocial - reduction
    unsupported := previous.unsupported.filter fun n => !n.startsWith "no CNSS ceiling applied" }
  let students := studentDependents26 c
  let infirm := adultInfirmDependents26 c
  let note := "ITS2026: retirement pensions exempt underCGI114A(d)(LF2026 Loi42-2025); CGI116G scale and CAMU rate preserved; employee CNSS pension contribution capped" ++
    (if students > 0 then "; CGI116D(1): qualifying dependent students under25 with justified studies and no distinct income; owners/CG/ITS_STUDENT_DEPENDENTS.md" else "") ++
    (if infirm > 0 then "; CGI116C(2)/D: qualifying adult infirm dependent, one part instead of half, within6.5part cap; owners/CG/ITS_ADULT_INFIRM_DEPENDENTS.md" else "")
  let note := note ++ "; CNSS pension branch ceiling14,400,000FCFA/year, DGIDInstruction0507,26March2026,CGI115commentaryp160; CGI116net deduction"
  let result := if (c.adults.map (·.pension)).all (· == 0) && students == 0 && infirm == 0 && reduction == 0 then previous else
    salaryOut c previous person26 CgGlobal.Y2026.Pit.its note (some (dependents26 c)) infirm
  let result := { result with detail := result.detail ++ [Out.d "cnssPensionCeiling" pensionCeiling26] }
  let extra := zeroSliceAdjustment26 c
  if extra == 0 then result else
    { result with
      incomeTax := result.incomeTax + extra
      detail := result.detail ++ [Out.dStr "itsZeroSlice" "CGI116A/116G(1),LF2026:1200FCFA per part on first slice including zero, active positive wages only; owners/CG/ITS_ZERO_SLICE.md"] }

def country25 : Country :=
  { CgTax.country with compute := out25, computeWith := fun _ c => out25 c }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year == "2025" then { m with pit := fun _ c => (out25 c).toJson }
  else if m.year == "2026" then { m with pit := fun _ c => (out26 c).toJson }
  else m

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end CgGlobal.Salary
