import CgGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
Republic of the Congo, national household income tax (IRPP 2025 and ITS 2026).
2025 IRPP:
- CGI Tome I (held: world/B08-central-africa-fr/cg/law/cgi_tome1.txt, SHA256 62cc3040ef966147eb91b65ab8751f96696481e342784036bdf65e76053b5f2b):
  - art. 4: chef de famille assessed on household income; wife separately assessed only on wages alone.
  - art. 11(2): global net annual income totals categories I–VII less art. 66-I deficits.
  - art. 38(7) (LF 2014, retained LF 2020): « Les pensions de retraite » exempt.
  - art. 50(1°): distributions by companies subject to IS included in IRPP.
  - art. 61-I(2°), 61-II: interest on sight or term deposits (« dépôts de sommes d'argent à vue ou à échéance fixe ») included in IRPP when paid or credited; art. 62(6°) exempts only « livrets de caisse d'épargne ».
  - art. 66-I: « Du déficit constaté pour une année dans une catégorie de revenus » (excluding « immeubles de plaisance ou servant de villégiature »).
  - art. 89: taxable income rounded down to 1,000 F, family quotient, IRVM credited against gross IRPP.
  - art. 95 (LFR 2016 Loi n° 20-2016 art. 19): 1% up to 464,000; 10% 464,001–1,000,000; 25% 1,000,001–3,000,000; 40% above 3,000,000; existing collection floor preserved.
  - art. 97: IRVM credited against IRPP without refund of excess.
- IRVM ordinary domestic dividend rate: 15% (CGI Tome II Livre III arts. 1(1), 3(1), 7–9, Loi n° 48-2014 art. 7, Loi n° 10-2015 art. 7; official SGG JO 2015-01-sp p. 13, 2015-05-sp p. 15).
2026 ITS:
- Loi n° 42-2025 du 31 décembre 2025 (LF 2026): CGI art. 114 A(d) exempts retirement pensions; arts. 116–116 G scale preserved; separate resident IRCM on dividends and interest is computed in CgGlobal.SecuritiesIncome.
Official URLs, hashes, years and conditions: owners/CG/PIT2025_STATUTE.md, SOURCES.json and AMENDMENT_READS.json.
-/
namespace CgGlobal.Salary
open TaxKernel TaxKernel.Global

def schedule25 : Schedule :=
  Schedule.ofList [(0, 100), (464000, 1000), (1000000, 2500), (3000000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem schedule25_valid : TaxKernel.Schedule.wf schedule25 = true := by decide

def perPart25 (q : Int) : Int := schedule25.tax Rule.unitDown q

def assessed25 (n2 r : Int) : Int :=
  let r := toMultiple .down 1000 r
  if r < CgTax.floorGlobal then 0 else quotient perPart25 n2 r


/-- CAMU Décret2024-133 Article2: "2,27% des pensions vieillesse et/ou d'invalidité";
    this contract pension is retirement pension. Source/conditions: owners/CG/PENSION_HEALTH.md. -/
def pensionHealth (c : HouseholdLine) : Int :=
  sumInts (c.adults.map fun a => CgTax.pct 227 (pos a.pension))

def pensionHealthNote : String :=
  " | CAMU Décret2024-133 Article2:2,27% des pensions vieillesse et/ou d'invalidité; retirement pension input; LF2025 Article9/LF2026 Article5; owners/CG/CAMU_SOURCES.json"

/-- CGI116D(1), national2026: justified studies before age25, no distinct income.
    The extra child flag asserts all statutory dependent/proof conditions.
    It is an extended-age exception; ordinary minor children need no new flag. -/
def studentDependents26 (c : HouseholdLine) : Nat :=
  ((TaxKernel.K.«children».arr c.raw).toList.filter fun j =>
    let age := TaxKernel.K.«age».int j 0
    age >= 21 && age < 25 && TaxKernel.K.«justifiedStudies».bool j false && TaxKernel.K.«noDistinctIncome».bool j true).length

/-- CGI116C(2)/116D, national2026: adult infirm dependent child counts as one
    full part instead of half (two half-parts total). The child flag asserts all
    statutory infirmity and dependency conditions. -/
def adultInfirmDependents26 (c : HouseholdLine) : Nat :=
  ((TaxKernel.K.«children».arr c.raw).toList.filter fun j =>
    TaxKernel.K.«age».int j 0 >= 21 && TaxKernel.K.«infirm».bool j false && TaxKernel.K.«noDistinctIncome».bool j true).length

def additionalInfirmDependents26 (c : HouseholdLine) : Nat :=
  ((TaxKernel.K.«children».arr c.raw).toList.filter fun j =>
    let age := TaxKernel.K.«age».int j 0
    age >= 21 && TaxKernel.K.«infirm».bool j false && TaxKernel.K.«noDistinctIncome».bool j true &&
      !(age < 25 && TaxKernel.K.«justifiedStudies».bool j false)).length

def dependents26 (c : HouseholdLine) : Nat :=
  c.childrenUnder 21 + studentDependents26 c + additionalInfirmDependents26 c

def parts26 (married : Bool) (kids : Nat) (extraHalfParts : Int := 0) : Int :=
  -- model review, 2 Dec 2026 (BL-CG-01). CGI art. 116 B (LF 2026, JO spécial 3-2026 p. 65): "Célibataire, divorcé ou veuf (sans
  -- enfant à charge) : 1 part ... Célibataire ou divorcé ayant un enfant à charge : 2 parts ... 2 enfants : 2,5 parts ...
  -- Marié sans enfant : 2 parts, un enfant : 2,5 parts": the first child of a single parent gives a whole part (as
  -- `CgTax.halfParts`). Before, this function gave 1.5 parts, and it is used only above the CNSS ceiling, so a single
  -- parent's tax jumped by about 410,000 F at 14,400,000 F of pay.
  min 13 ((if married then 4 else if kids == 0 then 2 else 3) + Int.ofNat kids + extraHalfParts)

def isResident (c : HouseholdLine) : Bool :=
  TaxKernel.K.«taxResident».bool c.raw true &&
    (TaxKernel.K.«adults».arr c.raw).all (fun j => TaxKernel.K.«taxResident».bool j true)

def salaryOut (c : HouseholdLine) (previous : Out) (person : Int → Int → CgTax.Person)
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

/-- 2025 global IRPP combining wages (after CNSS, CAMU and 20% allowance),
    ordinary dividends (CGI art. 50(1°)), ordinary deposit/claim interest
    (CGI art. 61-I(2°), excluding art. 62(6°) savings books), eligible rental
    deficits (CGI art. 66-I, excluding vacation properties), and qualifying
    real-regime business losses (CGI art. 66-I), with non-refundable 15% IRVM
    credit on ordinary domestic dividends (CGI arts. 89 and 97; Tome II Livre III
    art. 3(1), Loi 48-2014 art. 7, Loi 10-2015 art. 7). Positive rental income
    and positive self-employment remain unmodelled pending separate regime rules. -/
def out25 (c : HouseholdLine) : Out :=
  let baseNote :=
    "IRPP2025: CGI95(LF2016/LFR2016)1/10/25/40%, thresholds464000/1000000/3000000F; CGI89 rounding to1000F and CGI91 family quotient; retirement pensions exempt underCGI38(7)(LF2014, retainedLF2020); existing employee deductions and20% allowance preserved"
  let div : Int :=
    if c.dividends > 0 && !(TaxKernel.K.«cgDividendExempt».bool c.raw false) then c.dividends else 0
  let intInc : Int :=
    if c.interest > 0 && !(TaxKernel.K.«cgSavingsBookInterest».bool c.raw false) && !(TaxKernel.K.«cgInterestExempt».bool c.raw false) then c.interest else 0
  let rentalDeficit : Int :=
    if c.rentalIncome < 0 && !(TaxKernel.K.«cgVacationProperty».bool c.raw false) then c.rentalIncome else 0
  let seLoss (a : Adult) : Int :=
    if a.selfEmployment < 0 && !(TaxKernel.K.«cgBusinessLossNonQualifying».bool c.raw false) then a.selfEmployment else 0
  let seLossTotal : Int := sumInts (c.adults.map seLoss)
  let hasGlobalItems : Bool := div > 0 || intInc > 0 || rentalDeficit < 0 || seLossTotal < 0
  let wageOnly := salaryOut c (CgTax.out c) CgTax.person assessed25 baseNote
  if !hasGlobalItems then wageOnly else
  let kids := c.childrenUnder 21
  let ps := c.adults.map fun a => CgTax.person a.wages 0
  let p1 := ps.headD { social := 0, taxable := 0 }
  let a1 := c.adults.headD {}
  let wifeSeparate := c.married && c.adults.length = 2 &&
    (match c.adults[1]? with | some a => a.wages > 0 && a.selfEmployment = 0 | none => false)
  let hhCapitalAndRental : Int := div + intInc + rentalDeficit
  let irvm : Int :=
    if div > 0 && !(TaxKernel.K.«cgNoIrvmCredit».bool c.raw false) then divR .halfUp (15 * div) 100 else 0
  let (headBase, headGrossIrpp, otherTax, totalTaxable) :=
    if c.married && c.adults.length = 2 then
      if wifeSeparate then
        let b1 := pos (p1.taxable + hhCapitalAndRental + seLoss a1)
        let b2 := (ps.getD 1 p1).taxable
        (b1, assessed25 (parts26 true kids) b1, assessed25 (parts26 true 0) b2, b1 + b2)
      else
        let b := pos (sumInts (ps.map (·.taxable)) + hhCapitalAndRental + seLossTotal)
        (b, assessed25 (parts26 true kids) b, 0, b)
    else
      let adultItems := (ps.zip (c.adults.zip (List.range ps.length))).map fun (p, (a, i)) =>
        let b := pos (p.taxable + seLoss a + (if i = 0 then hhCapitalAndRental else 0))
        let g := assessed25 (parts26 false (if i = 0 then kids else 0)) b
        (b, g)
      let (b0, g0) := adultItems.headD (0, 0)
      let restTax := sumInts ((adultItems.drop 1).map Prod.snd)
      let totBase := sumInts (adultItems.map Prod.fst)
      (b0, g0, restTax, totBase)
  let headTotalTax := max headGrossIrpp irvm
  let totalTax := headTotalTax + otherTax
  let irvmCredit := min headGrossIrpp irvm
  let netIrppAfterIrvm := pos (headGrossIrpp - irvm)
  let unsup := wageOnly.unsupported.filter fun u =>
    if u.startsWith "capital income (IRVM" then false
    else if u.startsWith "rental income and capital gains" then (c.rentalIncome > 0 || c.capitalGains != 0)
    else if u.startsWith "self-employment" then (c.adults.map (·.selfEmployment)).any (· > 0)
    else true
  let capNote :=
    " | CGI arts. 11(2), 50(1°), 61-I(2°), 66-I, 89, 97: global IRPP includes ordinary dividends/deposit interest less eligible rental deficits and qualifying business losses; 15% domestic dividend IRVM credited without refund of excess"
  let extraDetail :=
    [Out.d "roundedHeadTaxableIncome" (toMultiple .down 1000 headBase)] ++
    (if div > 0 then
      [Out.d "grossIrpp" headGrossIrpp, Out.d "irvmWithheld" irvm,
       Out.d "irvmCredit" irvmCredit, Out.d "netIrppAfterIrvm" netIrppAfterIrvm]
     else [])
  { wageOnly with
    incomeTax := totalTax
    unsupported := unsup
    detail := [Out.d "taxableIncome" totalTaxable,
      Out.d "wifeAssessedSeparately" (if wifeSeparate then 1 else 0),
      Out.dStr "note" (baseNote ++ capNote ++ (if pensionHealth c > 0 then pensionHealthNote else ""))] ++ extraDetail }


/-- CGI116A/116G(1): the first slice includes zero. An actual positive wage
    rounded to zero taxable income still pays 1200 FCFA per family part;
    no active wage gives no salary tax. Source: owners/CG/ITS_ZERO_SLICE.md. -/
def zeroSlice26 (n2 r : Int) (active : Bool) : Int :=
  if active && toMultiple .down 1000 r == 0 then divR .down (1200 * n2) 2 else 0

/-- National2026 CNSS pension branch. DGID Instruction0507,26March2026,
    CGI115 commentary p160: "1 200 000 FCFA le mois, soit14 400 000 FCFA l'année".
    CGI116: employee retirement share precedes "une déduction de20%".
    2025 commencement remains unread; source/conditions in
    owners/CG/CNSS_PENSION_CEILING_2026.md. -/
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

def cnssReduction26 (c : HouseholdLine) : Int :=
  sumInts (c.adults.map fun a =>
    CgTax.pct CgTax.cnssRate (pos a.wages) - cnssPension26 a.wages)

def zeroSliceAdjustment26 (c : HouseholdLine) : Int :=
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

def out26 (c : HouseholdLine) : Out :=
  let previous := CgGlobal.Y2026.Pit.out26 c
  let reduction := cnssReduction26 c
  let ircmHandled := isResident c && !(TaxKernel.K.«cgIrcmExempt».bool c.raw false)
  let previous := { previous with
    employeeSocial := previous.employeeSocial - reduction
    unsupported := previous.unsupported.filter fun n =>
      !n.startsWith "no CNSS ceiling applied" &&
      -- model review, 2 Dec 2026 (BL-CG-02): the IBA of CGI arts. 93, 95 is charged on selfEmployment by CgGlobal.SecuritiesIncome
      !n.startsWith "self-employment not modelled" &&
      !(ircmHandled && n.startsWith "capital income (IRCM 15 %)") }
  let students := studentDependents26 c
  let infirm := adultInfirmDependents26 c
  let note := "ITS2026: retirement pensions exempt underCGI114A(d)(LF2026 Loi42-2025); CGI116G scale and CAMU rate preserved; employee CNSS pension contribution capped" ++
    (if students > 0 then "; CGI116D(1): qualifying dependent students under25 with justified studies and no distinct income; owners/CG/ITS_STUDENT_DEPENDENTS.md" else "") ++
    (if infirm > 0 then "; CGI116C(2)/D: qualifying adult infirm dependent, one part instead of half, within6.5part cap; owners/CG/ITS_ADULT_INFIRM_DEPENDENTS.md" else "")
  let note := note ++ "; CNSS pension branch ceiling14,400,000FCFA/year, DGIDInstruction0507,26March2026,CGI115commentaryp160; CGI116net deduction; owners/CG/CNSS_PENSION_CEILING_2026.md"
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
  if m.year == 2025 then { m with pit := fun _ c => (out25 c).toJson }
  else if m.year == 2026 then { m with pit := fun _ c => (out26 c).toJson }
  else m

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

-- PwC Worldwide Tax Summaries, Republic of Congo, Corporate - Other taxes (last reviewed 07 Aug 2026): pension branch "capped at XAF 14.4 million annually".
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Republic of Congo, 2026)
#guard pensionCeiling26 == 14400000

end CgGlobal.Salary
