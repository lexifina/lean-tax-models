import MaTax.Legacy
import MaGlobal.Corporate

/-! # Morocco 2026: IR on salaries and pensions; impôt sur les sociétés (1200)

* CGI art. 74-I as amended by LF 2026 art. 7-IV-10 (DGI Note circulaire 737, pit): family
  reduction 600 MAD per dependant, at most 3,600 (500 / 3,000 before), for income from 1 January 2026. The barème
  (art. 73, LF 2025) is not reported changed.
* Basic-scheme pensions: LF 60-24 pour 2025 art. 8-III-8° (read for the 2025 model, `MaTax.pensionReduction`): the
  art. 57-27° exemption applies to pensions acquired from 1 January 2026, so a basic-scheme pension leaves the taxable
  income in 2026 (the 2025 transitional 50 % reduction ends); complementary pensions keep the art. 60-I abatement.
* CNSS / AMO employee rates not re-read for 2026 (kept, noted).
* IS: Note 737 states the common-law rates in force for 2026: 20 % and 35 % for net profit of MAD 100 million or more
  (the end of the LF 2023 convergence, CGI art. 19-I, 247-XXXVII-A); minimum contribution 0,25 % kept. Credit
  institutions (the model's `financial` flag) and the withholding (retenue à la source) were not read: incomplete.
-/

namespace MaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common MaTax

def familyReduction26 (n : Nat) : Int := min 3600 (600 * n)

def out26 (c : Canon) : Out :=
  let a1 := c.adult1
  let kids := c.childrenUnder 28
  let basic := !((c.bool? "maPensionComplementary").getD false)
  let w5 := (c.bool? "w5Contrib").getD true
  let cn (g : Int) : Int := if w5 then cnssEmp g else 0
  let np (p : Int) : Int := if basic then 0 else netPension p
  let ni1 := pos (netSalary a1.wages - cn a1.wages) + a1.selfEmployment + np a1.pension
  let (ni2, spouseDep) := match c.adult2? with
    | some a2 => (pos (netSalary a2.wages - cn a2.wages) + a2.selfEmployment + np a2.pension, (if c.married then 1 else 0))
    | none => (0, 0)
  let claim2 := ni1 == 0 && ni2 > 0
  let red := familyReduction26 (kids + (if claim2 then 0 else spouseDep))
  let t1 := taxOn ni1
  let t2 := taxOn ni2
  let (t1', t2') := if claim2 then (t1, pos (t2 - red)) else (pos (t1 - red), t2)
  let es := sumInts (c.adults.map fun a => cn a.wages)
  Out.make c "MA" "MAD" (t1' + t2') (employeeSocial := es)
    (detail := [Out.d "taxableIncome" (ni1 + ni2), Out.d "taxBeforeCredits" (t1 + t2), Out.d "familyReduction" red,
      Out.d "pensionAbatement" (if basic then 0 else pensionAbatement a1.pension + (match c.adult2? with | some a => pensionAbatement a.pension | none => 0)),
      Out.d "fraisProfessionnels" (fraisPro a1.wages + (match c.adult2? with | some a => fraisPro a.wages | none => 0))])
    (unsupported := [if w5 then "CNSS 0,52 % + 3,96 % (6 000 a month cap) and AMO 2,26 % from the CNSS rate page (official secondary; not re-read for 2026), deducted (art. 59-II-A, III)" else "CNSS / AMO / pension contributions not modelled and not deducted (art. 59-II, III)",
      "pensions 2026: basic-scheme pensions exempt (art. 57-27°, LF 60-24 art. 8-III-8°); complementary pensions (maPensionComplementary) with the art. 60-I abatement; the pensioner's contributions not deducted",
      "rental income (art. 64, 73-II), interest and dividends (art. 73-II withholding) not modelled",
      "self-employment taken as net professional income (art. 30 ff. not read)"])

def k26 : Country :=
  { MaTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "CGI art. 74-I family reduction 600 / 3,600 (LF 2026 art. 7-IV-10, DGI NC 737: B); basic-scheme pensions exempt from 2026 (art. 57-27°, LF 60-24 art. 8-III-8°); barème art. 73 not reported changed; CNSS / AMO not re-read; Y2026/Pit.lean"

def isRate26 (taxable : Int) : Int := if taxable ≥ 100000000 then 3500 else 2000

/-- CGI247-XXXVII-C, LF60-24 art8: dated2026 dividend collection. -/
def ras26 : Wht :=
  { MaGlobal.ras with rules := MaGlobal.ras.rules.map fun r =>
      if r.kind == .dividend then { r with rateBp := 1125, statute := "CGI art. 247-XXXVII-C, Loi de finances 60-24 art. 8: 11.25 % on distributions from 1 January 2026" } else r }

def corporate26 : Family :=
  { MaGlobal.corporate with
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      if co.flags.contains "financial" then [] else
      let t := MaGlobal.isRegime.taxableProfit co
      [charge .cit "Impôt sur les sociétés" (MaGlobal.isRegime.beforeLosses co) (fun _ => t)
        (fun _ => max (divR .down (isRate26 t * t) BP) (MaGlobal.isRegime.minimumTax co))
        (statute := s!"CGI art. 19-I, 247-XXXVII-A: {isRate26 t} bp in 2026 (20 % / 35 % from MAD 100 million, DGI NC 737), art. 144-D (0,25 % minimum)")]
      ++ ras26.charges co }

def corporateFamilies26 : List Family := [corporate26]

def corporateUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.flags.contains "financial" then ["Impôt sur les sociétés (credit institutions): 2026 not modelled (incomplete)"] else [])

/- Guards. Family reduction: 3 dependants 1,800 (1,500 in 2025); 7 dependants capped 3,600 (3,000). -/
#guard familyReduction26 3 = 1800 ∧ familyReduction 3 = 1500 ∧ familyReduction26 7 = 3600 ∧ familyReduction 7 = 3000
/- A basic-scheme pension of 240,000: 5,040 in 2025 (half of 10,080), 0 in 2026. -/
def hP : Canon := { id := "p", adults := [{ age := 65, pension := 240000 }] }
#guard (k26.computeWith [] hP).incomeTax = 0 ∧ (MaTax.country.computeWith [] hP).incomeTax = 5040
/- IS: 200,000 of profit at 20 % = 40,000 in 2026; the 2025 code gives 17,50 % = 35,000 on the same company. -/
#guard isRate26 200000 = 2000 ∧ isRate26 100000000 = 3500 ∧ MaGlobal.isDue { profit := 200000, turnover := 1000000 } == 35000

end MaGlobal.Y2026
