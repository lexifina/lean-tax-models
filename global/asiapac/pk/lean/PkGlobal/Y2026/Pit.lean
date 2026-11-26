import PkTax.Basic

/-! # Pakistan: tax year 2027 (1 July 2026 - 30 June 2027), the year holding most of the second half of 2026

The 2025 model is tax year 2026 (July 2025 - June 2026, the year holding most of 2025); the 2026 model is tax year
2027. Finance Act, 2026 substitutes the salaried table of the Income Tax Ordinance 2001, First Schedule Part I Division I
(pakistan-law ordinances/2001/income-tax-ordinance/schedule-8.md at HEAD, fn. 2477; pit): 0 % to
600 000; 1 %; 11 % above 1 200 000; "Rs. 116,000 + 20%" above 2 200 000; 316 000 + 25 % above 3 200 000; 541 000 + 29 %
above 4 100 000; 976 000 + 32 % above 5 600 000; 1 424 000 + 35 % above 7 000 000. The general table (clause (1)) and
the pension table read in the same file are those of the 2025 model. Not read for tax year 2027 and kept, flagged: the
s. 4AB surcharge (substituted by the Finance Act 2026, new wording not read), s. 4C super tax, s. 5, s. 7B, credits,
EOBI. -/

namespace PkGlobal.Y2026.Pit
open TaxKernel PkTax

def salaried26 : Schedule :=
  Schedule.ofList [(0, 0), (600000, 100), (1200000, 1100), (2200000, 2000), (3200000, 2500), (4100000, 2900),
    (5600000, 3200), (7000000, 3500)]
#guard cum salaried26 1200000 = 6000 ∧ cum salaried26 2200000 = 116000 ∧ cum salaried26 3200000 = 316000 ∧
  cum salaried26 4100000 = 541000 ∧ cum salaried26 5600000 = 976000 ∧ cum salaried26 7000000 = 1424000
/- Year boundary: tax year 2026 (the 2025 model) 346 000 at 3.2 m and 616 000 + 35 % x 2.9 m = 1 631 000 at 7.0 m. -/
#guard cum salaried 3200000 = 346000 ∧ cum salaried 7000000 = 1631000
#guard cum salaried26 2200000 = cum salaried 2200000

def person26 (minWage : Option Int) (p : PersonIn) : PersonOut :=
  let podInTI := if p.pod > s7BLimit then p.pod else 0
  let prop := pos (p.rent - repairsAllowance p.rent)
  let tiRest := pos (p.salary + p.business + prop + podInTI - p.zakat)
  let ti := tiRest + p.pension
  -- Division I (2): salary income (incl. pension) "exceeds seventy-five per cent of his taxable income"
  let salariedT := 4 * (p.salary + p.pension) > 3 * ti && ti > 0
  let main := (if salariedT then salaried26 else general).tax r219 tiRest
  let pen := pensionSched.tax r219 p.pension
  let divI := main + pen
  let derivesSalary := p.salary + p.pension > 0
  let sur := if ti > surchargeThreshold then divR .halfUp (surchargeRate derivesSalary * divI) BP else 0
  let cDon := avgRateCredit divI ti (min p.donation (divR .down (donationCap * ti) BP))
  let cVps := if p.salary + p.business > 0 then avgRateCredit divI ti (min p.vps (divR .down (pensionFundCap * ti) BP)) else 0
  let cred := min divI (cDon + cVps)
  let s7B := if p.pod > s7BLimit then 0 else divR .halfUp (profitOnDebtRate * pos p.pod) BP
  let s5 := divR .halfUp (dividendRate * pos p.div) BP
  let stInc := ti + pos p.pod - podInTI + pos p.div
  let eobi := match minWage with
    | some w => if p.salary > 0 && p.age < 60 then 12 * divR .halfUp (eobiRate * w) BP else 0
    | none => 0
  { ti, salariedTable := salariedT, divI, credits := cred, surcharge := sur, superTax := superTax stInc, s7B, s5, eobi }

def compute26 (c : Canon) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let minWage := c.int? "pkMinWageMonthly"
  let zak := (c.int? "zakat").getD 0
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    ({ age := a.age, salary := a.wages, pension := a.pension, business := a.selfEmployment,
       rent := share c.rentalIncome i, pod := share c.interest i + childAttributedInterest c i, div := share c.dividends i,
       zakat := if i = 0 then zak else 0, donation := if i = 0 then c.charitable else 0,
       vps := if i = 0 then c.pensionContributions else 0 } : PersonIn)
  let rs := ps.map (person26 minWage)
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "PK" "PKR" (s fun r => r.divI - r.credits)
    (surtaxes := [("surcharge4AB", s (·.surcharge)), ("superTax4C", s (·.superTax)),
                  ("profitOnDebt7B", s (·.s7B)), ("dividend5", s (·.s5))])
    (employeeSocial := s (·.eobi))
    (detail := [Out.d "taxableIncome" (s (·.ti)), Out.d "taxBeforeCredits" (s (·.divI)),
      Out.d "credits61_63" (s (·.credits)),
      Out.dStr "table" (String.intercalate "," (rs.map fun r => if r.salariedTable then "salaried(Div I (2))" else "general(Div I (1))"))])
    (unsupported := (if c.capitalGains ≠ 0 then ["capital gains (s. 37/37A rates by holding period and acquisition date) not modelled; capitalGains ignored"] else []) ++
      (if minWage.isNone && c.adults.any (·.wages > 0) then ["EOBI employee contribution (EOBI Act s. 9B: 1 % of the notified minimum wage) needs pkMinWageMonthly; employeeSocial 0"] else []) ++
      (if c.interest ≠ 0 then ["profit on debt read as bank-deposit profit (Division IIIA (a), 20 %)"] else []) ++
      ["2026 (tax year 2027): only the salaried table was read (Finance Act 2026); s. 4AB surcharge (substituted, new wording not read), s. 4C super tax, Division I (1) general table and pension table as read at HEAD, s. 5, s. 7B and EOBI kept from tax year 2026", "provincial social security and workers' funds are employer-side; Workers' Welfare/Participation Funds not modelled"])

def k26 : Country :=
  { PkTax.country with
    name := "Pakistan (tax year 2027: July 2026 - June 2027)", year := "2027 (2026-27)", compute := compute26
    computeWith := fun _ c => compute26 c }

def evidence : String :=
  "Finance Act 2026: Income Tax Ordinance 2001 First Schedule Part I Division I salaried table substituted for tax year 2027 (pakistan-law schedule-8.md at HEAD, fn. 2477; pit); general and pension tables as read at HEAD; s. 4AB surcharge (new wording not read), s. 4C, s. 5, s. 7B, EOBI kept from tax year 2026"

/- Salary 3 600 000: tax year 2027 316 000 + 25 % x 400 000 = 416 000 (tax year 2026: 346 000 + 30 % x 400 000 = 466 000). -/
def h1 : Canon := { id := "p", adults := [{ age := 40, wages := 3600000 }] }
#guard (k26.computeWith [] h1).incomeTax = 416000 ∧ (PkTax.country.computeWith [] h1).incomeTax = 466000
/- Salary 1 000 000: 4 000 in both years. -/
def h0 : Canon := { id := "p", adults := [{ age := 40, wages := 1000000 }] }
#guard (k26.computeWith [] h0).incomeTax = 4000 ∧ (PkTax.country.computeWith [] h0).incomeTax = 4000

end PkGlobal.Y2026.Pit
