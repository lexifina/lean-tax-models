import UgTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Uganda: PIT for key 2026 (year of income 2025/26) and key 2027 (year of income 2026/27). Builder 3, eighth session.

The 2025 model is the year of income 2024/25 (1.x `UgTax`, ITA s. 2: twelve months ending 30 June); PLAN.md fiscal-year
rule: key 2026 = 2025/26, key 2027 = 2026/27 (in force on 2026-11-22).
* 2025/26: research F (`y2026/research/ug.json` pit, B): the Schedule 4 Part I table replaced from 1 July 2026 by the
  Income Tax (Amendment) Act 2026 is the 1.x table (URA notices 23.9.2026 and the PAYE-form notice, Internet Archive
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

/-- Non-resident individuals, year of income 2025/26 (the same table stood before 1 July 2025). Income Tax Act Cap. 338
(ULII revised edition 2024-12-23) Schedule 4 Part I para 2: "The income tax rates applicable to non-resident
individuals are— Chargeable income Rate of tax Not exceeding Ushs. 4,020,000 10% Exceeding Ushs. 4,020,000 but not
exceeding Ushs. 4,920,000 Ushs. 402,000 plus 20% of the amount by which chargeable income exceeds Ushs. 4,020,000.
Exceeding Ushs. 4,920,000 (a) Ushs. 582,000 plus 30% ... and (b) ... an additional 10% charged on the amount by which
chargeable income exceeds Ushs. 120,000,000." The URA Guide FY2025/26 prints the same table. Input `resident = false`;
the chargeable income is the resident computation's (wages and assessable interest). -/
def schedNR : Schedule :=
  Schedule.ofList [(0, 1000), (4020000, 2000), (4920000, 3000), (120000000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem schedNR_valid : TaxKernel.Schedule.wf schedNR = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard schedNR.tax Rule.unitDown 4020000 = 402000
#guard schedNR.tax Rule.unitDown 4920000 = 582000

def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

def out26 (c : HouseholdLine) : Out :=
  let o := relabel label26 (UgTax.out c)
  let js := TaxKernel.K.«adults».arr c.raw
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  if !(c.adults.zipIdx.any fun (_, i) => nr i) then o else
  let t := sumInts (c.adults.zipIdx.map fun (a, i) =>
    let ci := pos a.wages + pos (UgTax.interestShare c i)
    if nr i then schedNR.tax Rule.unitDown ci else UgTax.sched.tax Rule.unitDown ci)
  Out.make c "UG" "UGX" t (employeeSocial := o.employeeSocial) (detail := o.detail)
    (unsupported := o.unsupported ++ ["non-resident individual: Schedule 4 Part I para 2 rates; the tax on international payments to a non-resident (15 %) on interest, dividends and rent is not separated from the resident treatment"])

def k26 : Country := { UgTax.country with year := "2025/26", compute := out26, computeWith := fun _ c => out26 c }

def evidence26 : String :=
  "year of income 2025/26: resident Schedule 4 Part I table confirmed in official URA Guide FY2025/26, Eighth Edition, 2025-12-09; https://ura.go.ug/wp-content/uploads/2025/12/TAXATION-HANDBOOK-FY-2025-26-1.pdf; SHA256 2d217a0a4b787dc66e22b67ebcf00e46a61b66df5c4d6fbf15e512096b3dbd57; the new PAYE table commences 1 July 2026 and therefore belongs to key 2027. NSSF standing 5% source read in Act version 2022-01-07; later year-specific amendments not independently verified."

/-- Income Tax (Amendment) Act 2026, Schedule 4 Part I, year key 2027 (FY2026/27).
Official URA PAYE notice published 2026-09-07:
https://ura.go.ug/en/changes-to-paye-return-form-following-the-income-tax-amendment-act-2026/
held global/R4/ug/law/ug_ura_notice_paye_2026.html,
SHA256 4e8d7705639b08c600511d26b84ec93aa17dbbdc00bd27bc151722cc731f4b43.
"0 - 335,000 Nil"; "20% x (Chargeable income - 335,000)" up to 410,000;
"15,000 + 25% x (Chargeable income - 410,000)" up to 485,000;
"33,750 + 30% x (Chargeable income - 485,000)" up to 10,000,000;
above 10,000,000 add "10% x (Chargeable income - 10,000,000)".
Annual table is twelve times the monthly amounts. Commencement from 1 July 2026
confirmed by URA notice 2026-09-23, held ug_ura_notice_effective_date_2026.html,
SHA256 91ac0686e3945c919f086620f41d7004a0f7be31ae91cf0a862b2161f9df29fc.
The official notices resolve the booklet's earlier printing caveat; full Act text not held. -/
def sched27 : Schedule :=
  Schedule.ofList [(0, 0), (4020000, 2000), (4920000, 2500), (5820000, 3000), (120000000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched27_valid : TaxKernel.Schedule.wf sched27 = true := by decide

def tax27 (a : Adult) : Int := sched27.tax Rule.unitDown (pos a.wages)

def out27 (c : HouseholdLine) : Out :=
  let o := relabel label27 (UgTax.out c)
  let t := sumInts (c.adults.zipIdx.map fun (a, i) => sched27.tax Rule.unitDown (pos a.wages + UgTax.interestShare c i)) -- ITA ss. 17, 20, 139: same income inclusion; 2027 scale.
  Out.make c "UG" "UGX" t (employeeSocial := o.employeeSocial) (detail := o.detail) (unsupported := o.unsupported)

def k27 : Country := { UgTax.country with year := "2026/27", compute := out27, computeWith := fun _ c => out27 c }

def evidence27 : String :=
  "year of income 2026/27: Schedule 4 Part I resident rates and 1 July 2026 start confirmed by official URA PAYE notice 2026-09-07, https://ura.go.ug/en/changes-to-paye-return-form-following-the-income-tax-amendment-act-2026/, SHA256 4e8d7705639b08c600511d26b84ec93aa17dbbdc00bd27bc151722cc731f4b43; assent and commencement confirmed by official URA notice 2026-09-23, https://ura.go.ug/en/effective-date-of-the-income-tax-amendment-act-2026-and-the-excise-duty-amendment-act-2026/, SHA256 91ac0686e3945c919f086620f41d7004a0f7be31ae91cf0a862b2161f9df29fc. Held archived official pages read; full Act text not held. NSSF standing 5% source read in Act version 2022-01-07; later year-specific amendments not independently verified."

-- 600,000 a month: 2024/25 and 2025/26: 10,000 + 75,000 x 20 % + 190,000 x 30 % = 25,000 + 57,000 = 82,000 a month
def h1 : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 7200000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax == 12 * 82000
#guard (k26.computeWith [] h1).incomeTax == (UgTax.country.computeWith [] h1).incomeTax
-- non-resident, 7,200,000 a year: 582,000 + 30 % x 2,280,000 = 1,266,000 (resident 984,000: 282,000 less)
def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def h1NR : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 7200000 }], raw := rawNR }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1NR).incomeTax == 1266000
-- 2026/27: 33,750 + 115,000 x 30 % = 68,250 a month
#guard (k27.computeWith [] h1).incomeTax == 12 * 68250
#guard (k27.computeWith [] h1).employeeSocial == (UgTax.country.computeWith [] h1).employeeSocial
-- the threshold moved: 335,000 a month pays 10,000 a month to 2025/26 and nothing in 2026/27
def h2 : HouseholdLine := { id := "b", adults := [{ age := 40, wages := 4020000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h2).incomeTax == 120000
#guard (k27.computeWith [] h2).incomeTax == 0
-- 485,000 a month: 33,750 a month in 2026/27 (2025/26: 25,000 + 75,000 x 30 % = 47,500)
def h3 : HouseholdLine := { id := "c", adults := [{ age := 40, wages := 5820000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k27.computeWith [] h3).incomeTax == 12 * 33750
#guard (k26.computeWith [] h3).incomeTax == 12 * 47500
-- the 10 % addition above 10,000,000 a month kept: 11,000,000 a month
def h4 : HouseholdLine := { id := "d", adults := [{ age := 40, wages := 132000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k27.computeWith [] h4).incomeTax - (k26.computeWith [] h4).incomeTax == 12 * (68250 - 82000)
#guard ((k27.computeWith [] h1).detail.lookup "year") == some (Lean.Json.str label27)

end UgGlobal.Y2026.Pit
