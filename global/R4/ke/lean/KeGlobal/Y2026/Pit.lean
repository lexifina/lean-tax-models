import KeTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Kenya 2026: income tax (PAYE) of a resident individual and the employee NSSF contribution

PAYE bands, personal relief 28,800, SHIF 2.75 % and AHL 1.5 % unchanged per KRA's official Finance Act 2026 summary
(research ke.json pit, B; Act text not read). NSSF Act 2013 (Cap. 258) Third Schedule, year 4 from February 2026 (NSSF
notice to employers, A; NSSF statement of 4.6.2026: in force): LEL 9,000, UEL 108,000 a month (Tier I 540 + Tier II
5,940); January 2026 is still year 3 (LEL 8,000, UEL 72,000). `out26` is the 1.x `KeTax.out` with that month split
(the input `nssfUEL` still wins for every month; `"w5Contrib": false` keeps Tier I only, at the LEL of each month).
Builder 3 (fifth session). -/

namespace KeGlobal.Y2026.Pit
open TaxKernel KeTax

def nssfLEL4 : Int := 9000
def nssfUELYear4 : Int := 108000
/-- Year 4 (February-December 2026): 6 % of min(wage, max(LEL 9,000, UEL)). -/
def nssfMonth4 (uel m : Int) : Int := pct nssfRate (min (pos m) (max nssfLEL4 uel))

/-- ITA (Cap. 470) s. 30 (KRA consolidation of 2026): "A resident individual in receipt of taxable income shall be
entitled to a tax relief in this Act referred to as the personal relief." An adult with `resident = false` gets no
personal relief (in force throughout 2026; the Head B bands are the same). -/
def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

def person26 (uelIn : Option Int) (a : Adult) (w5 : Bool) (relief : Bool := true) (pen : Int := 0)
    (don : Int := 0) : Person :=
  let w := pos a.wages
  let uel3 := uelIn.getD (if w5 then nssfUELYear3 else nssfLEL)
  let uel4 := uelIn.getD (if w5 then nssfUELYear4 else nssfLEL4)
  let nssf := perPeriodIdx 12 (fun i m => if i = 0 then nssfMonth uel3 m else nssfMonth4 uel4 m) w
  let shif := perPeriod 12 shifMonth w
  let ahl := perPeriod 12 ahlMonth w
  /- ITA s. 22A (1) (KRA consolidation 2026): the deduction is "limited to the lesser of (a) the sum of the
     contributions made by the employee to registered funds in the year; or (b) thirty per cent of the employee's
     pensionable income in the year; or (c) three hundred and sixty thousand shillings"; NSSF contributions count
     as contributions to a registered fund (s. 22 (8)); s. 22B (2): the same limits for a registered individual
     retirement fund. `pen` = the household's `pensionContributions` (the first adult's). -/
  let penDed := min (nssf + pos pen) (min (pct pensionPct w) pensionCap)
  /- s. 15 (2) (w): "any donation in that year of income to a charitable organization whose income is exempt from
     tax under paragraph 10 of the First Schedule to this Act ..." is deducted (`don` = `charitable`). -/
  let ti := pos (w - penDed - shif - ahl - pos don)
  let t := pos (sched.tax Rule.unitDown ti - (if ti > 0 && relief then personalRelief else 0))
  { tax := t, taxable := ti, nssf := nssf, shif := shif, ahl := ahl }

def out26 (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let uelIn := c.int? "nssfUEL"
  let js := TaxKernel.K.«adults».arr c.raw
  let ps := c.adults.zipIdx.map (fun (a, i) =>
    person26 uelIn a w5 (match js[i]? with | some j => !adultNonResident j | none => true)
      (if i = 0 then c.pensionContributions else 0) (if i = 0 then c.charitable else 0))
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 then ["interest and dividends: final withholding (Third Schedule Head B para. 3) not modelled"] else []) ++
    (if c.rentalIncome ≠ 0 then ["rental income (s. 6A residential rental income tax) not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["capital gains (Eighth Schedule) not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  Out.make c "KE" "KES" (sumInts (ps.map (·.tax)))
    (surtaxes := [("AffordableHousingLevy", sumInts (ps.map (·.ahl)))])
    (employeeSocial := sumInts (ps.map (·.nssf)) + sumInts (ps.map (·.shif)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "nssf" (sumInts (ps.map (·.nssf))),
      Out.d "shif" (sumInts (ps.map (·.shif))), Out.d "nssfUELMonthly" (max nssfLEL4 (uelIn.getD (if w5 then nssfUELYear4 else nssfLEL4))),
      Out.dStr "note" "individual taxation (s. 45 repealed); annual Head B bands less personal relief 28,800; NSSF, SHIF and AHL deducted (ss. 15(2)(ac),(ae), 22A)"])
    (unsupported := unsup ++ [if w5 then "NSSF 2026: January at year-3 limits (8,000 / 72,000), February-December at year 4 (9,000 / 108,000, NSSF notice)" else "NSSF Tier II: Upper Earnings Limit not applied (w5Contrib false): Tier I only, at the LEL (8,000 in January, 9,000 from February 2026)",
      "insurance relief (Head A para. 2), post-retirement medical fund and mortgage interest deductions need inputs not in the contract",
      "wages paid evenly over 12 months (NSSF, SHIF minimum and AHL are monthly)",
      "2026: PAYE bands, relief, SHIF and AHL from KRA's Finance Act 2026 summary (Act text not read)"])

def k26 : Country :=
  { KeTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax Act Head B bands, relief 28,800, SHIF 2.75 %, AHL 1.5 % unchanged per KRA's Finance Act 2026 summary (B); NSSF Third Schedule year 4 from February 2026: LEL 9,000, UEL 108,000 (NSSF notice, A); Y2026/Pit.lean (builder 3)"

/- Year 4 top: 6 % of 108,000 = 6,480 a month (year 3: 4,320); 50,000 a month: 3,000 in both. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nssfMonth4 nssfUELYear4 200000 = 6480 ∧ nssfMonth nssfUELYear3 200000 = 4320
#guard nssfMonth4 nssfUELYear4 50000 = 3000 ∧ nssfMonth nssfUELYear3 50000 = 3000
/- Tier I only: LEL 9,000 (540) against 8,000 (480). -/
#guard nssfMonth4 nssfLEL4 100000 = 540 ∧ nssfMonth nssfLEL 100000 = 480
def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 2400000 }] }
/- 200,000 a month: 2026 = 4,320 (January, year 3) + 11 x 6,480 = 75,600; 2025 = 2,160 (January, year 2) + 11 x 4,320 = 49,680. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).employeeSocial = 75600 + 66000
#guard (person26 none { age := 40, wages := 2400000 } true).nssf = 75600 ∧ (person nssfUELYear3 { age := 40, wages := 2400000 } true).nssf = 49680
/- The tax moves with the deduction (pension cap 360,000 not reached): taxable 2,400,000 - 75,600 - SHIF - AHL. -/
#guard (person26 none { age := 40, wages := 2400000 } true).taxable + 75600 = (person nssfUELYear3 { age := 40, wages := 2400000 } true).taxable + 49680
/- 50,000 a month: 36,000 in 2026 (12 x 3,000); 2025 had January at year 2 (2,160): 35,160. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person26 none { age := 40, wages := 600000 } true).nssf = 36000 ∧ (person nssfUELYear3 { age := 40, wages := 600000 } true).nssf = 35160
/- 30,000 a month (below every UEL): equal in both years. -/
#guard (person26 none { age := 40, wages := 360000 } true).tax = (person nssfUELYear3 { age := 40, wages := 360000 } true).tax ∧
  (person26 none { age := 40, wages := 360000 } true).nssf = 21600
/- s. 30: a non-resident employee pays the resident's tax plus the 28,800 personal relief. -/
def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def hNR : HouseholdLine := { id := "n", adults := [{ age := 40, wages := 1200000 }], raw := rawNR }
def hR : HouseholdLine := { id := "r", adults := [{ age := 40, wages := 1200000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hNR).incomeTax = (k26.computeWith [] hR).incomeTax + 28800

end KeGlobal.Y2026.Pit

-- B8 statute tests: begin
/- B8 (wrong-number detection): the 2026 PAYE path of a resident employee, by hand from the Act's values.
KES 1,200,000 a year (100,000 a month): NSSF Act 2013 Third Schedule, January 2026 year 3: 6 % x min(100,000, UEL 72,000)
= 4,320; February-December year 4: 6 % x min(100,000, UEL 108,000) = 6,000 x 11 = 66,000; total 70,320. SHIF (Social
Health Insurance (General) Regulations 2024): 2.75 % x 100,000 = 2,750 x 12 = 33,000. AHL (Affordable Housing Act 2024
s. 4): 1.5 % x 100,000 = 1,500 x 12 = 18,000. ITA s. 22A: min(70,320, 30 % x 1,200,000, 360,000) = 70,320. Taxable
1,200,000 - 70,320 - 33,000 - 18,000 = 1,078,680. Third Schedule Head B para 1: 10 % x 288,000 = 28,800 + 25 % x
100,000 = 25,000 + 30 % x (1,078,680 - 388,000) = 207,204 -> 261,004; s. 30 personal relief 28,800 -> 232,204 for a
resident; a non-resident (no relief) 261,004.
KES 12,000,000 a year (1,000,000 a month): NSSF 4,320 + 11 x 6,480 = 75,600; SHIF 27,500 x 12 = 330,000; AHL 15,000 x 12
= 180,000; pension deduction min(75,600, 360,000) = 75,600; taxable 11,414,400; 28,800 + 25,000 + 30 % x 5,612,000 =
1,683,600 + 32.5 % x 3,600,000 = 1,170,000 + 35 % x 1,814,400 = 635,040 -> 3,542,440 - 28,800 = 3,513,640.
KES 120,000 a year (10,000 a month): SHIF 2.75 % x 10,000 = 275 < KES 300 minimum -> 300 x 12 = 3,600; NSSF 600 x 12 =
7,200; AHL 150 x 12 = 1,800; taxable 107,400 -> 10,740 less relief 28,800 -> 0. -/
-- provenance: statute (ITA Cap. 470 Third Schedule Head B para 1, s. 30, s. 22A; NSSF Act 2013 Third Schedule years 3-4; SHI (General) Regulations 2024 reg. 18; Affordable Housing Act 2024 s. 4, via anchor anchor_KeTax_sched / anchor_KeTax_personalRelief / anchor_KeGlobal_Y2026_Pit_nssfUELYear4_a21)
#guard (KeGlobal.Y2026.Pit.k26.computeWith [] KeGlobal.Y2026.Pit.hR).incomeTax == 232204
#guard (KeGlobal.Y2026.Pit.k26.computeWith [] KeGlobal.Y2026.Pit.hNR).incomeTax == 261004
#guard (KeGlobal.Y2026.Pit.k26.computeWith [] KeGlobal.Y2026.Pit.hR).employeeSocial == 70320 + 33000
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 1200000 } true).taxable == 1078680
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 12000000 } true).tax == 3513640
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 12000000 } true).ahl == 180000
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 120000 } true).shif == 3600
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 120000 } true).nssf == 7200
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 120000 } true).ahl == 1800
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 120000 } true).tax == 0
/- ITA s. 22A (1): the pension deduction is the least of the contributions, 30 % of pensionable income and KES 360,000.
2,400,000 a year with 400,000 contributed: NSSF 75,600 + 400,000; 30 % = 720,000; cap 360,000 binds; SHIF 66,000, AHL
36,000: taxable 2,400,000 - 360,000 - 66,000 - 36,000 = 1,938,000. 1,080,000 a year (90,000 a month) with 400,000
contributed: NSSF 4,320 + 11 x 5,400 = 63,720; 30 % = 324,000 binds; SHIF 2,475 x 12 = 29,700; AHL 1,350 x 12 = 16,200:
taxable 1,080,000 - 324,000 - 29,700 - 16,200 = 710,100. -/
-- provenance: statute (ITA Cap. 470 s. 22A (1) (b)-(c), s. 22 (8), via anchor anchor_KeTax_sched)
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 2400000 } true (pen := 400000)).taxable == 1938000
#guard (KeGlobal.Y2026.Pit.person26 none { age := 40, wages := 1080000 } true (pen := 400000)).taxable == 710100
-- B8 statute tests: end
