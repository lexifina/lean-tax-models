import R4Common

/-! # MU 2025: Social (P3-P7; generated from specs/pkgs/mu.json)

Contribution Sociale Généralisée (employer) (Social Contribution and Social Benefits Act 2021 s. 4 (1) (a) (ii), (b) (ii); First Schedule Part II (Rs 50 000)): s. 4 (1): "(a) where a participant, other than a self-employed, earns, in a month, remuneration not exceeding the amount specified in Part II of the First Schedule - ... (ii) the participant's employer shall ... pay ... social contribution at the rate of 3 per cent of that remuneration; (b) where a participant ... earns, in a month, remuneration exceeding the amount specified in Part II of the First Schedule - ... (ii) the participant's employer shall ... pay ... social contribution at the rate of 6 per cent of that remuneration"; First Schedule "PART II 50,000 rupees". The rate applies to the whole remuneration (a notch).

National Savings Fund, employer contribution (2,5 % of the basic wage up to the National Pensions Act Fifth Schedule monthly ceiling: Rs 28 570 from 1 July 2025, Rs 29 710 from 1 July 2026) (National Savings Fund Act 1995 ss. 2, 5 (1) and First Schedule item 2 (c) (employer 2,5 %; as replaced by Act 37 of 2011, amended by Act 7 of 2020); MRA Guide to Employers on Pension Contributions (October 2025, p. 9) 'as from 01 July 2025 ... Monthly 28,570' (table subtitle prints 'Effective as from 01 July 2024'); MRA NPF/NSF Contributions and Monthly PAYE/CSG/NSF Return tables (mra_monthly_paye_csg_nsf_return.html) 'as from 01 July 2026 ... Monthly 29,710'): First Schedule: '(c) Any other employee: 2.5% (by employer), 1% (by employee)'.

Training levy (Human Resource Development Act, 1,5 % of the basic wage) (Human Resource Development Act 2003 (Act 27 of 2003) s. 18 (1)-(2), (5C) and First Schedule ('One and a half per cent'); MRA consolidation to Act 12 of 2023; Finance Acts 2024-2026 held: no change to the rate): S. 18 (1): 'every employer shall, in respect of every employee, other than a household worker pay a training levy'; (2): 'payable on the employee's total basic wage or salary, excluding overtime, bonuses and allowances ... at the rate specified in the First Schedule'; (5C) (1 July 2023 - 30 June 2025): 1,5 % (0,75 % National Training Fund + 0,75 % Workfare Programme Fund).

Portable Retirement Gratuity Fund, employer contribution (4,5 % of monthly remuneration; workers above Rs 200 000 a month not covered) (Workers' Rights Act 2019 s. 87, 90 (1) (e), 94 (1) (MRA consolidation to Act 13 of 2026); Workers' Rights (Portable Retirement Gratuity Fund) Regulations 2020, GN 39 of 2020, reg. 3 (1) (a) and First Schedule Parts I-III ('4.5% of monthly remuneration', SMEs from 1 January 2023) (MRA download)): WRA s. 94 (1): every employer other than one with a private pension scheme pays 'the contributions ... in respect of each worker in his employment, at such rate as may be prescribed'; s. 90 (1) (e) excludes 'a worker drawing a monthly basic wage or salary of more than 200,000 rupees'; GN 39/2020 First Schedule Part III: 'Rate of contribution by employer 4.5% of monthly remuneration'. Read as an employer social contribution (2200) to a public fund (Ministry of social security, collected by the MRA). (FT 4 gap). -/

namespace MuGlobal
open TaxKernel TaxKernel.Global

def csg : Family :=
  R4.payrollNotchFamily .sscEmployer "Contribution Sociale Généralisée (employer)" 300 600 50000 "Social Contribution and Social Benefits Act 2021 s. 4 (1) (a) (ii), (b) (ii); First Schedule Part II (Rs 50 000)"

def csgT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 600000, employees := 1 } }
#guard ((csg.run [] csgT []).map (·.due)) == [18000]
def csgU : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 600012, employees := 1 } }
#guard ((csg.run [] csgU []).map (·.due)) == [36000]

def nsfWithCap (monthlyCap : Int) (capCite : String) : Family :=
  R4.payrollCapFamily .sscEmployer "National Savings Fund, employer contribution" 250 (12 * monthlyCap) ("National Savings Fund Act 1995 ss. 2, 5 (1) and First Schedule item 2 (c) (employer 2,5 % of basic wage up to National Pensions Act Fifth Schedule monthly maximum); " ++ capCite) (level := .social)

def nsf : Family :=
  nsfWithCap 28570 "2025-26 (1 July 2025 - 30 June 2026): MRA Guide to Employers on Pension Contributions (October 2025, p. 9) 'as from 01 July 2025 ... Monthly 28,570' (annual cap 12 × Rs 28,570 = Rs 342,840; table subtitle prints 'Effective as from 01 July 2024')"

def nsfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 449760, employees := 1 } }
#guard ((nsf.run [] nsfT []).map (·.due)) == [8571]
#guard (((nsfWithCap 29710 "2026-27").run [] nsfT []).map (·.due)) == [8913]

def hrdLevy : Family :=
  R4.payrollFamily .payroll "Training levy (Human Resource Development Act, 1,5 % of the basic wage)" 150 "Human Resource Development Act 2003 (Act 27 of 2003) s. 18 (1)-(2), (5C) and First Schedule ('One and a half per cent'); MRA consolidation to Act 12 of 2023; Finance Acts 2024-2026 held: no change to the rate" (level := .central)

def hrdLevyT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((hrdLevy.run [] hrdLevyT []).map (·.due)) == [15000]

def prgf : Family :=
  R4.payrollNotchFamily .sscEmployer "Portable Retirement Gratuity Fund, employer contribution (4,5 % of monthly remuneration; workers above Rs 200 000 a month not covered)" 450 0 200000 "Workers' Rights Act 2019 s. 87, 90 (1) (e), 94 (1) (MRA consolidation to Act 13 of 2026); Workers' Rights (Portable Retirement Gratuity Fund) Regulations 2020, GN 39 of 2020, reg. 3 (1) (a) and First Schedule Parts I-III ('4.5% of monthly remuneration', SMEs from 1 January 2023) (MRA download)"

def prgfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 2400000, employees := 1 } }
#guard ((prgf.run [] prgfT []).map (·.due)) == [108000]
def prgfU : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 2400012, employees := 1 } }
#guard ((prgf.run [] prgfU []).map (·.due)) == [0]

def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["CSG employer: 3 % / 6 % by monthly remuneration (Rs 50 000 notch); for a company the average monthly wage decides; domestic-service rates (Part III) not applied"] else []) ++ (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["PRGF: a company line without an employee count gets no PRGF charge (the Rs 200 000 test needs the monthly wage per worker)"] else []) ++ (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["NSF employer: employee age bounds (ages 18-64, NSF Act s. 2 and Second Schedule), minimum insurable remuneration, public-sector/export-enterprise categories, basic-wage exclusions (bonuses, overtime, allowances) and monthly nearest-rupee rounding are not distinguished on R4.payrollCapFamily"] else [])

end MuGlobal
