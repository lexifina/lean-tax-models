import CnmoGlobal.Pit

/-!
# Macau SAR 2025: Social Security Fund contribution, employer part (2200)
Secondary-source sweep, (guide facts; Lei n.º 4/2010 not read): PwC Worldwide Tax Summaries, Macau SAR, Individual - Other taxes, last reviewed 9 June 2025 (copy of 2025-12-15): a fixed MOP 90 a month is paid for
each resident employee, two thirds (MOP 60) by the employer and one third by the employee. Modelled as MOP 60 x 12 = MOP 720 a
year from the employer for each adult with wages. Non-resident workers (a different fixed levy) and part-time rates are not
distinguished: every wage earner is taken as a full-time resident employee (flagged).
-/

namespace CnmoGlobal.Social
open TaxKernel TaxKernel.Global

/-- Macau SAR Social Security Fund: MOP 60 a month (employer two thirds of MOP 90) per resident employee, MOP 720 a year. -/
def ssfF : Family :=
  { name := "2200 Social Security Fund contribution (employer MOP 60 a month)", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
        charge .sscEmployer "Social Security Fund contribution (employer, MOP 60 a month)" 720 id id
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Lei n.º 4/2010 (not read); MOP 90 a month per resident employee, employer two thirds, from PwC WWTS Macau SAR, Individual - Other taxes (reviewed 9 June 2025)") }

/-- Imposto profissional of a resident employee (model quality sweep, 1 Dec 2026; the model had no PIT): taxable income =
wages less the 25 % standard deduction (PwC WWTS Macau SAR, Individual - Deductions: "A standard deduction of 25% of
taxable income is available for both self-employed individuals and salaried employees"); progressive and cumulative table,
0 % to MOP 144,000, then 7 / 8 / 9 / 10 / 11 / 12 % from 144,000 / 164,000 / 184,000 / 224,000 / 304,000 / 424,000 (PwC,
Taxes on personal income, 2026); less the budget law's 30 % reduction of the tax on 2026 income (PwC, Significant
developments; the 2025 budget the same, Y2026/Model.lean). The MOP 198,000 exemption at 65 or over (or 60 % disability)
is not applied. -/
def ipSched : Schedule := Schedule.ofList [(0, 0), (144000, 700), (164000, 800), (184000, 900), (224000, 1000), (304000, 1100), (424000, 1200)]
def ipTaxable (w : Int) : Int := pos w - pos w / 4
def ipTax (w : Int) : Int :=
  let t := ipSched.tax Rule.unitDown (ipTaxable w)
  t - t * 3 / 10
def ipStatute : String := "Regulamento do Imposto Profissional (Lei n.º 2/78/M): 25 % standard deduction, table 0 % to MOP 144,000 then 7-12 %, budget-law reduction of 30 % of the tax (PwC WWTS Macau SAR 2026: Taxes on personal income, Deductions, Significant developments)"

def ipF : Family :=
  { name := "1100 imposto profissional (employees)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .pit "Imposto profissional (salaries tax)" a.wages ipTaxable (fun _ => ipTax a.wages)
          (event := s!"adult {k + 1}") (statute := ipStatute) }

/-- The employee's third of the MOP 90 a month (PwC: "two thirds ... by the employer and one third by the employee"). -/
def ssfEeF : Family :=
  { name := "2100 Social Security Fund contribution (employee MOP 30 a month)", covers := [.sscEmployee],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
        charge .sscEmployee "Social Security Fund contribution (employee, MOP 30 a month)" 360 id id
          (event := s!"adult {k + 1}") (level := .social)
          (statute := "Lei n.º 4/2010 (not read); MOP 90 a month per resident employee, one third (MOP 30) by the employee, from PwC WWTS Macau SAR, Individual - Other taxes") }

def families : List Family := [ssfF, ipF, ssfEeF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => a.wages > 0) then ["2200 Macau SAR Social Security Fund: each wage earner taken as a full-time resident employee (part-time and non-resident workers' amounts not modelled)"] else [])

#guard (ssfF.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 300000 }] } } []).map (·.due) == [720]
#guard (ssfF.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 0 }] } } []).map (·.due) == []
-- MOP 300,000: taxable 225,000; 1,400 + 1,600 + 3,600 + 10 % x 1,000 = 6,700; less 30 % = 4,690
#guard ipTax 300000 == 4690
#guard ipTax 192000 == 0

end CnmoGlobal.Social
