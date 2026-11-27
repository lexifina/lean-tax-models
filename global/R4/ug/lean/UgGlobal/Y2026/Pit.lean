import UgTax.Basic

/-! # Uganda: PIT for key 2026 (year of income 2025/26) and key 2027 (year of income 2026/27). eighth session.

The 2025 model is the year of income 2024/25 (1.x `UgTax`, ITA s. 2: twelve months ending 30 June); PLAN.md fiscal-year
rule: key 2026 = 2025/26, key 2027 = 2026/27 (in force on 2026-11-22).
* 2025/26: (pit): the Schedule 4 Part I table replaced from 1 July 2026 by the
  Income Tax (Amendment) Act 2026 is the 1.x table (URA notices 23.9.2026 and the PAYE-form notice, archive
  20261002 / 20261013), so Jan-Jun 2026 and the year 2025/26 keep it. `k26` = the 1.x with the year label.
* 2026/27: the replaced table (monthly): 0-335,000 nil; 20 % to 410,000; 15,000 + 25 % to 485,000; 33,750 + 30 %
  above; + 10 % above 10,000,000 (official secondary, Act text not read: B). Annual: 4,020,000 / 4,920,000 / 5,820,000
  / 120,000,000. NSSF 5 % employee share not re-read (kept, flagged). -/

namespace UgGlobal.Y2026.Pit
open TaxKernel

def relabel (lbl : String) (o : Out) : Out :=
  { o with detail := o.detail.map (fun kv => if kv.1 == "year" then (kv.1, Lean.Json.str lbl) else kv),
           unsupported := o.unsupported.filter (fun s => !(s.startsWith "Income Tax (Amendment) Act 2025")) }

def label26 : String := "year of income 2025/26 (1 July 2025 - 30 June 2026)"
def label27 : String := "year of income 2026/27 (1 July 2026 - 30 June 2027)"

def out26 (c : Canon) : Out := relabel label26 (UgTax.out c)

def k26 : Country := { UgTax.country with year := "2025/26", compute := out26, computeWith := fun _ c => out26 c }

def evidence26 : String :=
  "year of income 2025/26: Schedule 4 Part I table as in 2024/25 (B: the table the Income Tax (Amendment) Act 2026 replaces from 1.7.2026 is the 1.x table, URA notices, archived copy); NSSF 5 % not re-read"

/-- Income Tax (Amendment) Act 2026, Schedule 4 Part I as replaced from 1 July 2026, annual (the 10 % addition above
120,000,000 as a band, as the 1.x does). -/
def sched27 : Schedule :=
  Schedule.ofList [(0, 0), (4020000, 2000), (4920000, 2500), (5820000, 3000), (120000000, 4000)]

def tax27 (a : Adult) : Int := sched27.tax Rule.unitDown (pos a.wages)

def out27 (c : Canon) : Out :=
  let o := relabel label27 (UgTax.out c)
  let t := sumInts (c.adults.zipIdx.map fun (a, i) => sched27.tax Rule.unitDown (pos a.wages + UgTax.interestShare c i)) -- ITA ss. 17, 20, 139: same income inclusion; 2027 scale.
  Out.make c "UG" "UGX" t (employeeSocial := o.employeeSocial) (detail := o.detail) (unsupported := o.unsupported)

def k27 : Country := { UgTax.country with year := "2026/27", compute := out27, computeWith := fun _ c => out27 c }

def evidence27 : String :=
  "year of income 2026/27: Schedule 4 Part I replaced by the Income Tax (Amendment) Act 2026 from 1.7.2026 (URA PAYE notice and booklet FY 2026/27, archived copy; Act text not read: B); NSSF 5 % not re-read"

-- 600,000 a month: 2024/25 and 2025/26: 10,000 + 75,000 x 20 % + 190,000 x 30 % = 25,000 + 57,000 = 82,000 a month
def h1 : Canon := { id := "a", adults := [{ age := 40, wages := 7200000 }] }
#guard (k26.computeWith [] h1).incomeTax == 12 * 82000
#guard (k26.computeWith [] h1).incomeTax == (UgTax.country.computeWith [] h1).incomeTax
-- 2026/27: 33,750 + 115,000 x 30 % = 68,250 a month
#guard (k27.computeWith [] h1).incomeTax == 12 * 68250
#guard (k27.computeWith [] h1).employeeSocial == (UgTax.country.computeWith [] h1).employeeSocial
-- the threshold moved: 335,000 a month pays 10,000 a month to 2025/26 and nothing in 2026/27
def h2 : Canon := { id := "b", adults := [{ age := 40, wages := 4020000 }] }
#guard (k26.computeWith [] h2).incomeTax == 120000
#guard (k27.computeWith [] h2).incomeTax == 0
-- 485,000 a month: 33,750 a month in 2026/27 (2025/26: 25,000 + 75,000 x 30 % = 47,500)
def h3 : Canon := { id := "c", adults := [{ age := 40, wages := 5820000 }] }
#guard (k27.computeWith [] h3).incomeTax == 12 * 33750
#guard (k26.computeWith [] h3).incomeTax == 12 * 47500
-- the 10 % addition above 10,000,000 a month kept: 11,000,000 a month
def h4 : Canon := { id := "d", adults := [{ age := 40, wages := 132000000 }] }
#guard (k27.computeWith [] h4).incomeTax - (k26.computeWith [] h4).incomeTax == 12 * (68250 - 82000)
#guard ((k27.computeWith [] h1).detail.lookup "year") == some (Lean.Json.str label27)

end UgGlobal.Y2026.Pit
