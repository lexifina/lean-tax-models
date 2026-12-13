import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `LaTax/Basic.lean` by y2026/tools/pit_copy.py (namespace LaTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Laos: income tax on salaries (resident), social security (private-sector employee), 2025

Access tier A for the tax (two dated laws, a mid-year change); the social-security wage ceiling is not reached.
Sources: Lao Official Gazette (laoofficialgazette.gov.la, "ນິຕິກໍາ / ກົດໝາຍ" lists, read 2026-11-20), scans OCR'd with
tesseract `lao` (tessdata_best) and the tables read on the page images; files in `la/law/rescue/` (sha256 in SHA256SUMS):
* Law on Income Tax No. 67/NA of 18 June 2019 (`pit2019.pdf`, gazette id 1581, status "old version"):
  - art. 35(1): exempt "ເງິນເດືອນ ແລະ ເງິນລາຍໄດ້ອືນ ແຕ່ ຫນຶ່ງລ້ານສາມແສນກີບ ລົງມາ" (salary up to 1,300,000 kip);
  - art. 36(2): salary tax computed and withheld monthly;
  - art. 39(1) table (p. 18 of the law, image): monthly income to 1,300,000 0 %; 1,300,000-5,000,000 5 % (185,000);
    5,000,000-15,000,000 10 % (1,000,000; cumulative 1,185,000); 15,000,000-25,000,000 15 % (1,500,000; 2,685,000);
    25,000,000-65,000,000 20 % (8,000,000; 10,685,000); over 65,000,000 25 %;
  - art. 39(5): 10 % of dividends and of rent; art. 35(11): bank-deposit interest exempt.
  The Law No. 01/NA of 7 August 2021 amending tax laws replaced only arts. 14, 16, 18 and 73 of this law (its art. 3).
* Law on Income Tax (amended), adopted by National Assembly resolution 164/NA of 25 June 2025, promulgated by presidential decree of August 2025
  (`pit2025.pdf`, gazette id 2597, published 19 June 2026, status "current"):
  - art. 74: "ມີຜົນສັກສິດ ນັບແຕວັນທີ 1 ກັນຍາ 2025" (in force from 1 September 2025), replacing Law 67/NA;
  - art. 38(1) table (p. 18, image): to 2,500,000 0 %; 2,500,000-5,000,000 5 % (125,000); 5,000,000-15,000,000 10 %
    (1,000,000; cumulative 1,125,000); 15,000,000-25,000,000 15 % (2,625,000); 25,000,000-65,000,000 20 %
    (10,625,000); over 65,000,000 25 %; the bands "ຈະມີການປັບປຸງ ຕາມຄາແຮງງານຂັ້ນຕໍ່າ" (adjusted with the minimum wage);
  - art. 34(1): salary at the government's minimum wage is exempt; art. 34(12) bank-deposit interest exempt;
    art. 38(5.1) dividends 10 %, (5.3) rent 10 %.
* Law on Social Security (amended) No. 54/NA of 27 June 2018 (`ssl2018.pdf`, gazette id 1442): art. 74(2.2)
  employee of an enterprise "ຫ້າຈຸດຫ້າ ສ່ວນຮ້ອຍ (5,5%) ຂອງເງິນປະກັນຕົນ"; art. 77: the government sets the ceiling
  of the insured wage (not reached). The 2025 edict amended only arts. 34 and 38 (pension conditions).
Household mapping: `wages` = a year's salary paid evenly (perPeriodIdx 12: months 1-8 under Law 67/NA, months 9-12
under the 2025 law); individual taxation; `dividends` and `rentalIncome` taxed at 10 % of the amount (the law taxes the
gross rent); `interest` read as bank-deposit interest (exempt). Rounding: whole kip, down (no rule printed).
-/

namespace LaTax26
open TaxKernel

/-- Law 67/NA (2019) art. 39(1) monthly bands, kip. -/
def sched2019 : Schedule := Schedule.ofList [(0, 0), (1300000, 500), (5000000, 1000), (15000000, 1500), (25000000, 2000), (65000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2019_valid : TaxKernel.Schedule.wf sched2019 = true := by decide
/-- Law on Income Tax (amended 2025) art. 38(1) monthly bands, kip; in force from 1 September 2025 (art. 74). -/
def sched2025 : Schedule := Schedule.ofList [(0, 0), (2500000, 500), (5000000, 1000), (15000000, 1500), (25000000, 2000), (65000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2025_valid : TaxKernel.Schedule.wf sched2025 = true := by decide

/- Each law's printed cumulative column. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched2019.tax Rule.unitDown 5000000 = 185000 ∧ sched2019.tax Rule.unitDown 15000000 = 1185000 ∧
  sched2019.tax Rule.unitDown 25000000 = 2685000 ∧ sched2019.tax Rule.unitDown 65000000 = 10685000
#guard sched2025.tax Rule.unitDown 5000000 = 125000 ∧ sched2025.tax Rule.unitDown 15000000 = 1125000 ∧
  sched2025.tax Rule.unitDown 25000000 = 2625000 ∧ sched2025.tax Rule.unitDown 65000000 = 10625000

-- Y2026: the amended law's art. 38(1) scale (in force from 1.9.2025, art. 74) in every month of 2026
/-- Month `i` (0 = January) of 2026: the amended law's scale. -/
def monthTax (_i : Nat) (m : Int) : Int :=
  sched2025.tax Rule.unitDown (pos m)

def salaryTax (wages : Int) : Int := perPeriodIdx 12 monthTax wages

-- the insured-wage ceiling, LAK a month (SSL art. 77 leaves it to the government; figure PwC Lao PDR 7.8.2026)
def sscCeiling26 : Int := 4500000
-- Y2026: the insured wage is capped at LAK 4 500 000 a month (SSL art. 77; PwC Lao PDR 7.8.2026; errata reviewer R14)
/-- SSL art. 74(2.2): 5.5 % of the insured wage (ceiling of art. 77 not reached: applied without a ceiling). -/
def sscMonth (m : Int) : Int := divR .down (550 * min (pos m) sscCeiling26) BP
def ssc (wages : Int) : Int := perPeriod 12 sscMonth wages

/-- Input `adults[i].laPublicPersonnel` = true: the adult is public personnel insured in the civil-service scheme. Absent: not. -/
def pubAt (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (Lean.Json.arr xs) =>
    match xs[i]? with
    | some a => (match a.getObjVal? TaxKernel.K.«laPublicPersonnel».name with | .ok (Lean.Json.bool true) => true | _ => false)
    | none => false
  | _ => false

/-- SSL No. 54/NA art. 74(1.2): public employees pay 8 % of the insured pay (no ceiling applied: art. 77 amount not established). -/
def sscMonthPub (m : Int) : Int := divR .halfUp (800 * pos m) BP
/-- Instruction 0819/MoF art. 33 ex. 1-2 and Law 67/NA art. 35(9): the salary-tax base is the wage less the employee's social contribution. -/
def pubTax (wages : Int) : Int := perPeriodIdx 12 (fun i m => monthTax i (pos m - sscMonthPub m)) wages

-- Y2026: Law on Income Tax (amended, NA resolution 164/NA of 25 June 2025, in force 1 September 2025 per art. 74;
-- Lao Official Gazette id 2597, held pit2025.pdf p. 25, sha256 25b7fe4d6eabb1047fc1b3890bd7346c87b99df883cfe36d2ead5b99de92deed):
-- Art. 50 (Amended) annual reconciliation schedule for Art. 33(1) employment income, kip.
def sched2025Annual : Schedule :=
  Schedule.ofList [(0, 0), (30000000, 500), (60000000, 1000), (180000000, 1500), (300000000, 2000), (780000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2025Annual_valid : TaxKernel.Schedule.wf sched2025Annual = true := by decide

/- Art. 50 (Amended) printed cumulative column (p. 25): 1,500,000; 13,500,000; 31,500,000; 127,500,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched2025Annual.tax Rule.unitDown 60000000 = 1500000 ∧
  sched2025Annual.tax Rule.unitDown 180000000 = 13500000 ∧
  sched2025Annual.tax Rule.unitDown 300000000 = 31500000 ∧
  sched2025Annual.tax Rule.unitDown 780000000 = 127500000

/-- Law on Income Tax (amended 2025) art. 51 (Amended): annual dependent deduction from annual employment income
("ລາຍຈ່າຍທີ່ອະນຸຍາດໃຫ້ຫັກອອກຈາກລາຍໄດ້ປະຈໍາປີ ແມ່ນ ລາຍຈ່າຍຂອງຜູ້ມີພາລະລ້ຽງດູບຸກຄົນ ທີ່ບໍ່ມີລາຍຮັບພາຍໃນຄອບຄົວ ທີ່ມີຊື່ໃນສໍາມະໂນຄົວຂອງຜູ້ກ່ຽວ ເປັນຕົ້ນ ພໍ່, ແມ່, ເມຍ ຫຼື ຜົວ, ລູກອາຍຸ ຕ່ຳກວ່າ ສິບແປດປີ ແລະ ຜູ້ບໍ່ມີຄວາມສາມາດທາງດ້ານການປະພຶດ ແຕ່ບໍ່ໃຫ້ເກີນ ສາມຄົນ ສູງສຸດບໍ່ໃຫ້ເກີນ ຫ້າລ້ານກີບ ຕໍ່ຄົນຕໍ່ປີ"):
LAK 5,000,000 per qualifying dependent per year, capped at 3 dependents per taxpayer (max LAK 15,000,000/year).
Conditions (art. 51 and MoF Instruction No. 0819/MoF art. 36, gazette id 1792):
- child under 18 (`age < 18`): modelled (unable to work by age under law);
- no income (`income`, `wages`, `childEarnings`, `childInvestmentIncome` <= 0; absent defaults to 0): modelled;
- registered in the taxpayer's family book: assumed for household children;
- spouse/parents/incapacitated adult dependents: not modelled (requires official certification of inability to work
  due to old age, disability, or chronic illness under MoF Instruction art. 36, not represented in canonical input). -/
def depDedPerPerson : Int := 5000000
def depMaxPerTaxpayer : Nat := 3

def childHasNoIncome (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«children».name with
  | .ok (Lean.Json.arr xs) =>
    match xs[i]? with
    | some cj =>
      TaxKernel.K.«income».int cj + TaxKernel.K.«wages».int cj + TaxKernel.K.«childEarnings».int cj + TaxKernel.K.«childInvestmentIncome».int cj ≤ 0
    | none => true
  | _ => true

def qualifyingChildren (c : HouseholdLine) : Nat :=
  (c.children.zipIdx.filter fun (ch, i) => ch.age < 18 && childHasNoIncome c i).length

/-- Annual employment income tax for one adult with `n` qualifying dependents under arts. 50-51 (Amended).
When `n = 0`, returns `baseTax` unchanged. -/
def adultTaxWithDeps (baseTax annBase : Int) (n : Nat) : Int :=
  if n == 0 then baseTax
  else
    let ded := depDedPerPerson * Int.ofNat (min depMaxPerTaxpayer n)
    min baseTax (sched2025Annual.tax Rule.unitDown (pos (annBase - ded)))

/-- Household employment income tax after arts. 50-51 annual dependent deduction.
Under MoF Instruction art. 36 (pp. 49-53), earning taxpayers in the same family book allocate qualifying dependents
among themselves (each dependent claimed once, at most 3 per taxpayer); for a two-adult household the minimum total
tax over valid allocations `(d0, d1)` with `d0 <= 3`, `d1 <= 3`, `d0 + d1 <= nKids` is taken (symmetric in adult order). -/
def householdSalaryTax (c : HouseholdLine) : Int :=
  let nKids := qualifyingChildren c
  let pairs := c.adults.zipIdx.map fun (a, k) =>
    let isPub := pubAt c k
    let base := if isPub then pubTax a.wages else salaryTax a.wages
    let annBase := if isPub then pos (a.wages - perPeriod 12 sscMonthPub a.wages) else pos a.wages
    (base, annBase)
  match pairs with
  | [] => 0
  | [(b0, a0)] => adultTaxWithDeps b0 a0 (min depMaxPerTaxpayer nKids)
  | [(b0, a0), (b1, a1)] =>
    if nKids == 0 then b0 + b1
    else
      let maxD0 := min depMaxPerTaxpayer nKids
      (List.range (maxD0 + 1)).foldl (fun best d0 =>
        let d1 := min depMaxPerTaxpayer (nKids - d0)
        let t := adultTaxWithDeps b0 a0 d0 + adultTaxWithDeps b1 a1 d1
        min best t) (b0 + b1)
  | ps => sumInts (ps.map Prod.fst)

def out (c : HouseholdLine) : Out :=
  let wt := householdSalaryTax c
  let ss := sumInts (c.adults.zipIdx.map fun (a, k) => if pubAt c k then perPeriod 12 sscMonthPub a.wages else ssc a.wages)
  let divTax := divR .down (1000 * pos c.dividends) BP
  let rentTax := divR .down (1000 * pos c.rentalIncome) BP
  Out.make c "LA" "LAK" wt (surtaxes := [("dividendTax", divTax), ("rentalIncomeTax", rentTax)])
    (employeeSocial := ss)
    (detail := [Out.d "salaryTaxJanAug" (sumInts (c.adults.map fun a => perPeriodIdx 12 (fun i m => if i < 8 then monthTax i m else 0) a.wages)),
      Out.dStr "note" "2026: amended Law on Income Tax (2025) art. 38(1) for every month (in force from 1 September 2025, art. 74) and arts. 50-51 annual dependent deduction (LAK 5,000,000 per qualifying child under 18, max 3 per taxpayer); bank-deposit interest exempt (art. 34(12)); dividends and rent 10 %"])
    (unsupported := (if c.adults.any (fun a => a.wages > 0) then ["social security: the insured-wage ceiling of LAK 4,500,000 a month is PwC's (2026); the government decision of SSL art. 77 itself was not read"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) then ["self-employment: taxed on a line of its own: 5 % of the net profit as a micro-enterprise (arts. 26-29), or with simplifiedRegime 2 % of businessRevenue above LAK 100,000,000 (art. 38 (3.4)); an enterprise above micro size bears 20 % (art. 15) as a company"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: 2 % of the sale price of shares or land (art. 39(3) / 38(3)) needs the price"] else []) ++
      ["minimum wage (2025 law art. 34(1) and the note to art. 38(1)): bands used as printed; a government minimum-wage change in 2026 was not checked"])

-- Y2026
def country : Country := { code := "LA", name := "Laos", currency := "LAK", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched2019.progressive = true := by decide
theorem sched2025_progressive : sched2025.progressive = true := by decide

/-- The scaffold's theorems refer to `sched`: the schedule in force at the start of 2025. -/
abbrev sched := sched2019

/- The 2025 law cuts tax at every income: the bands above 1,300,000 shift down by 60,000 of tax at most. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (List.range 200).all fun k => let m : Int := 500000 * k; sched2025.tax Rule.unitDown m ≤ sched2019.tax Rule.unitDown m
#guard sched2019.tax Rule.unitDown 70000000 - sched2025.tax Rule.unitDown 70000000 = 60000

/- Art. 50-51 (Amended) annual dependent deduction guards (2026):
   Single earner at LAK 180,000,000 (top of 10 % band): 0/1/2/3/4 children under 18 -> 13.5M / 13.0M / 12.5M / 12.0M / 12.0M;
   child age 18 does not qualify; two-earner household allocation is symmetric in adult order. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "g0", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [] }).incomeTax = 13500000
#guard (out { id := "g1", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [{ age := 5 }] }).incomeTax = 13000000
#guard (out { id := "g2", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [{ age := 5 }, { age := 8 }] }).incomeTax = 12500000
#guard (out { id := "g3", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).incomeTax = 12000000
#guard (out { id := "g4", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }, { age := 15 }] }).incomeTax = 12000000
#guard (out { id := "g18", year := 2026, adults := [{ age := 35, wages := 180000000 }], children := [{ age := 18 }] }).incomeTax = 13500000
#guard (out { id := "gsym1", year := 2026, adults := [{ age := 35, wages := 300000000 }, { age := 35, wages := 120000000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }, { age := 15 }] }).incomeTax =
  (out { id := "gsym2", year := 2026, adults := [{ age := 35, wages := 120000000 }, { age := 35, wages := 300000000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }, { age := 15 }] }).incomeTax


/- O3b pins (2026). Hand arithmetic from the cited texts:
   sscCeiling26: PwC Lao PDR (7.8.2026) "base capped at LAK 4,500,000 a month" (SSL art. 77: amount set by the government; decision not held).
   ssc below the ceiling: 40,000,008 / 12 = 3,333,334 a month; 5.5 % = 183,333.37 -> 183,333; x 12 = 2,199,996.
   public personnel 8 % (SSL 54/NA art. 74(1.2)): 123,456,000 / 12 = 10,288,000; 8 % = 823,040; x 12 = 9,876,480;
     base 10,288,000 - 823,040 = 9,464,960; art. 38(1): 125,000 + 10 % x 4,464,960 = 571,496; x 12 = 6,857,952.
   annual scale top band (art. 50 amended): 127,500,000 + 25 % x (800,000,000 - 780,000,000) = 132,500,000. -/
-- provenance: independent (PwC Worldwide Tax Summaries Lao PDR, reviewed 7.8.2026: insured-wage ceiling LAK 4,500,000 a month)
#guard sscCeiling26 = 4500000
-- provenance: statute (SSL 54/NA art. 74(2.2) employee 5.5 %; arithmetic above)
#guard ssc 40000008 = 2199996
-- provenance: statute (SSL 54/NA art. 74(1.2) 8 %; Law on Income Tax (amended 2025) art. 38(1), law/la_ita2025_gazette2597_p20_ocr_o3b.txt)
#guard perPeriod 12 sscMonthPub 123456000 = 9876480 ∧ pubTax 123456000 = 6857952
-- provenance: statute (Law on Income Tax (amended 2025) art. 50 annual scale, 25 % above 780,000,000; held p. 25 OCR)
#guard sched2025Annual.tax Rule.unitDown 800000000 = 132500000

/- Public employee, LAK 240,000,000, one child of 5 (arts. 50-51 amended, SSL art. 74(1.2)):
   monthly 20,000,000; 8 % = 1,600,000; base 18,400,000; art. 38(1): 1,125,000 + 15 % x 3,400,000 = 1,635,000; x 12 = 19,620,000.
   Annual: 240,000,000 - 12 x 1,600,000 = 220,800,000; less 5,000,000 = 215,800,000;
   art. 50: 13,500,000 + 15 % x 35,800,000 = 18,870,000 (< 19,620,000, taken). Social 12 x 1,600,000 = 19,200,000.
   Dividends 123,456,789 x 10 % = 12,345,678; rent 98,765,432 x 10 % = 9,876,543 (rounded down).
   Private employee LAK 120,000,000: Jan-Aug detail 8 x (125,000 + 10 % x 5,000,000 = 625,000) = 5,000,000. -/
def hPub26 : HouseholdLine :=
  { id := "pub", year := 2026, adults := [{ age := 35, wages := 240000000 }], children := [{ age := 5 }],
    dividends := 123456789, rentalIncome := 98765432,
    raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("laPublicPersonnel", Lean.Json.bool true)]])] }
-- provenance: statute (Law on Income Tax (amended 2025) arts. 38(1), 50-51; SSL 54/NA art. 74(1.2); dividend/rent 10 % Law 67/NA (2019) art. 39(5), the amended text's item not re-read; arithmetic above)
#guard (out hPub26).incomeTax = 18870000 ∧ (out hPub26).employeeSocial = 19200000 ∧
  (out hPub26).surtaxes.lookup "dividendTax" = some 12345678 ∧ (out hPub26).surtaxes.lookup "rentalIncomeTax" = some 9876543
-- provenance: statute (Law on Income Tax (amended 2025) art. 38(1); arithmetic above)
#guard (out { id := "jd", year := 2026, adults := [{ age := 35, wages := 120000000 }] }).detail.lookup "salaryTaxJanAug" == some (Lean.toJson (5000000 : Int))

end LaTax26
