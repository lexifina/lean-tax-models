import KeTax.Basic

/-! # Kenya 2026: income tax (PAYE) of a resident individual and the employee NSSF contribution

PAYE bands, personal relief 28,800, SHIF 2.75 % and AHL 1.5 % unchanged per KRA's official Finance Act 2026 summary
(pit, B; Act text not read). NSSF Act 2013 (Cap. 258) Third Schedule, year 4 from February 2026 (NSSF
notice to employers, A; NSSF statement of 4.6.2026: in force): LEL 9,000, UEL 108,000 a month (Tier I 540 + Tier II
5,940); January 2026 is still year 3 (LEL 8,000, UEL 72,000). `out26` is the 1.x `KeTax.out` with that month split
(the input `nssfUEL` still wins for every month; `"w5Contrib": false` keeps Tier I only, at the LEL of each month).
(fifth session). -/

namespace KeGlobal.Y2026.Pit
open TaxKernel KeTax

def nssfLEL4 : Int := 9000
def nssfUELYear4 : Int := 108000
/-- Year 4 (February-December 2026): 6 % of min(wage, max(LEL 9,000, UEL)). -/
def nssfMonth4 (uel m : Int) : Int := pct nssfRate (min (pos m) (max nssfLEL4 uel))

def person26 (uelIn : Option Int) (a : Adult) (w5 : Bool) : Person :=
  let w := pos a.wages
  let uel3 := uelIn.getD (if w5 then nssfUELYear3 else nssfLEL)
  let uel4 := uelIn.getD (if w5 then nssfUELYear4 else nssfLEL4)
  let nssf := perPeriodIdx 12 (fun i m => if i = 0 then nssfMonth uel3 m else nssfMonth4 uel4 m) w
  let shif := perPeriod 12 shifMonth w
  let ahl := perPeriod 12 ahlMonth w
  /- NSSF Act Third Schedule [s. 20(2)] 2026 rows: “3 | 8,000 | 2 times National Average Earnings” for January and “4 | 9,000 | 3 times National Average Earnings” for February-December. Official NSSF Act (Cap. 258), revised 31 December 2022, https://www.nssf.or.ke/download/download-the-nssf-act?wpdmdl=3590, SHA-256 10dce6536209bc6230c55b63087d652ed2b9502c32121ceb856d41ad3b701625. -/
  let tierIDeductible := perPeriodIdx 12 (fun i m => nssfTierIMonth (if i = 0 then nssfLEL else nssfLEL4) m) w
  /- ITA s. 22A and NSSF Act ss. 20(3), 21(2)(c)-(d): Tier I/II credits are separate; Tier II moves only to an approved contracted-out scheme. No scheme-status input is present, so the deduction uses Tier I only. Income Tax Act (Cap. 470), legislation as at 1 July 2026, https://www.kra.go.ke/images/publications/Income-Tax-Act-2026.pdf, SHA-256 ef818d43b034941e98c03fd53a544eb4e494698f92b39e605ef744d8722a8d81. -/
  let penDed := min tierIDeductible (min (pct pensionPct w) pensionCap)
  let ti := pos (w - penDed - shif - ahl)
  let t := pos (sched.tax Rule.unitDown ti - (if ti > 0 then personalRelief else 0))
  { tax := t, taxable := ti, nssf := nssf, shif := shif, ahl := ahl }

def out26 (c : Canon) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let uelIn := c.int? "nssfUEL"
  let ps := c.adults.map (fun a => person26 uelIn a w5)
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
      "NSSF Tier II deduction requires an approved contracted-out scheme; scheme status is not an input",
      "insurance relief (Head A para. 2), post-retirement medical fund and mortgage interest deductions need inputs not in the contract",
      "wages paid evenly over 12 months (NSSF, SHIF minimum and AHL are monthly)",
      "2026: PAYE bands, relief, SHIF and AHL from KRA's Finance Act 2026 summary (Act text not read)"])

def k26 : Country :=
  { KeTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax Act Head B bands, relief 28,800, SHIF 2.75 %, AHL 1.5 % unchanged per KRA's Finance Act 2026 summary (B); NSSF Third Schedule year 4 from February 2026: LEL 9,000, UEL 108,000 (NSSF notice); Y2026/Pit.lean"

/- Year 4 top: 6 % of 108,000 = 6,480 a month (year 3: 4,320); 50,000 a month: 3,000 in both. -/
#guard nssfMonth4 nssfUELYear4 200000 = 6480 ∧ nssfMonth nssfUELYear3 200000 = 4320
#guard nssfMonth4 nssfUELYear4 50000 = 3000 ∧ nssfMonth nssfUELYear3 50000 = 3000
/- Tier I only: LEL 9,000 (540) against 8,000 (480). -/
#guard nssfMonth4 nssfLEL4 100000 = 540 ∧ nssfMonth nssfLEL 100000 = 480
def hHi : Canon := { id := "a", adults := [{ age := 40, wages := 2400000 }] }
/- 200,000 a month: 2026 = 4,320 (January, year 3) + 11 x 6,480 = 75,600; 2025 = 2,160 (January, year 2) + 11 x 4,320 = 49,680. -/
#guard (k26.computeWith [] hHi).employeeSocial = 75600 + 66000
#guard (person26 none { age := 40, wages := 2400000 } true).nssf = 75600 ∧ (person nssfUELYear3 { age := 40, wages := 2400000 } true).nssf = 49680
/- The tax moves with the deduction (pension cap 360,000 not reached): taxable 2,400,000 - 75,600 - SHIF - AHL. -/
#guard (person26 none { age := 40, wages := 2400000 } true).taxable + 75600 = (person nssfUELYear3 { age := 40, wages := 2400000 } true).taxable + 49680
/- 50,000 a month: 36,000 in 2026 (12 x 3,000); 2025 had January at year 2 (2,160): 35,160. -/
#guard (person26 none { age := 40, wages := 600000 } true).nssf = 36000 ∧ (person nssfUELYear3 { age := 40, wages := 600000 } true).nssf = 35160
/- 30,000 a month (below every UEL): equal in both years. -/
#guard (person26 none { age := 40, wages := 360000 } true).tax = (person nssfUELYear3 { age := 40, wages := 360000 } true).tax ∧
  (person26 none { age := 40, wages := 360000 } true).nssf = 21600

end KeGlobal.Y2026.Pit
