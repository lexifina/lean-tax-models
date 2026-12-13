import AlTax.Params
import Lean.Data.Json

/-!
# Albania 2025: employment income tax, investment income tax, employee contributions

Unit: the individual (Ligj 29/2023 neni 21: each person's annual tax base). Child deductions go to the parent with
the higher annual taxable income (neni 23 (1)). Investment income received jointly is the higher earner's (neni 15
(3)); with flat rates this changes nothing, so the household's investment income is taxed once.

Employment income (neni 12 (5)) is the gross pay: the law deducts no employee contribution from it. The annual tax is
computed on the year (neni 21-24); monthly withholding uses 1/12 of the same amounts (neni 23 (2)), which gives the same
tax for equal monthly pay.
-/

namespace AlTax
open TaxKernel

/-- VKM 77/2015 Kreu III pika 4(a): "pjesa e të punësuarit 9.4%" (bp), contracts under 87 hours a month. -/
def ssEmployeeUnder87 : Int := 940

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

/-- Ordinary employee, equal monthly pay: social insurance is bounded (Ligj 7703 neni 10),
health insurance has the minimum but no maximum (Udhëzimi 23/2014 pika 3.1.7:
"nuk mund të jetë nën kufirin e pagës minimale në shkallë vendi dhe pa kufi maksimal").
The existing combined monthly half-up rounding is retained. -/
def contribMonth (g : Int) (year : Nat := 2025) (ss : Int := ssEmployee) : Int :=
  if g ≤ 0 then 0 else
  let socialBase := clamp (minWageFor year) (maxWageFor year) g
  let healthBase := max (minWageFor year) g
  divR .halfUp (socialBase * ss + healthBase * healthEmployee) BP

/-- VKM 77/2015 III.1: "Shuma minimale mujore e kontributeve"; III.3(a)-(b):
"pjesa e të punësuarit 9.5%" social and "pjesa e të punësuarit 1.7%" health.
For annual pay below twelve monthly minima, the paid-period input contract states
that each month actually worked satisfies the monthly minimum: stated wages are
the contribution base, without an annual minimum. Existing monthly rounding is
retained as a proxy when individual payroll periods are unavailable. Higher pay
retains the existing twelve-month ceiling computation. Applies 2025 and 2026.
Official DPT consolidation through VKM 702/2024 (13.11.2024), held AL_vkm77.pdf,
SHA256 7a861489d34dccf3e974a92e7777931c3590edb9cce1bee7022fcb0536097c7e;
https://tatime.gov.al/wp-content/uploads/2026/09/vkm-nr.-77-date-28.1.2015-_per-kontributet-e-detyrueshme-dhe-perfitimet-nga-sistemi-i-sigurimeve-shoqerore-dhe-sigurimi-i-kujdesit-shendetesor_-ndryshuar_.pdf -/
def contribYear (w : Int) (year : Nat := 2025) (ss : Int := ssEmployee) : Int :=
  sumInts (months.map fun m =>
    if w < 12 * minWageFor year then
      divR .halfUp (pos (monthOf w m) * (ss + healthEmployee)) BP
    else contribMonth (monthOf w m) year ss)

/-- VKM 77/2015 III.1, III.3 (a)-(b): the monthly contribution is computed on not less than the minimum monthly wage
(40 000 lekë in 2025, 50 000 lekë from 1 January 2026) for each month worked. With the input `adults[].monthsPaid`
(the number of months of the year in which the wage was paid, 1 to 12) the stated wage is spread over those months
and each month bears the minimum and the maximum base; without it a wage below twelve minima is read as part of a
year (see `contribYear`). -/
def contribPaid (w mp : Int) (year : Nat := 2025) (ss : Int := ssEmployee) : Int :=
  sumInts ((List.range mp.toNat).map fun k =>
    let m : Int := Int.ofNat k + 1
    contribMonth (w * m / mp - w * (m - 1) / mp) year ss)

/-- Employment income tax of one person with `kids` children allotted (neni 21, 22, 24). -/
def empTax (wage kids : Int) : Int :=
  if wage ≤ 0 then 0 else
  let ded := personalDeduction wage + kids * childDeduction
  divR .halfUp (empSchedule.ticks (pos (wage - ded))) BP

/-- Business income (net) of one person: 0 % if gross business income is at most 14 M (neni 69 (1) (dh); gross taken
as the net amount given: reading), else neni 24 (2). -/
def busTax (se : Int) : Int :=
  if se ≤ busZeroLimit then 0 else divR .halfUp (busSchedule.ticks se) BP

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let kids : Int := c.childrenUnder childAgeLimit
  -- children to the higher earner (neni 23 (1))
  let top := ws.foldl max 0
  let idxTop := (ws.findIdx? (· == top)).getD 0
  let taxes := (ws.zipIdx).map fun (w, i) => empTax w (if i == idxTop then kids else 0)
  let empT := sumInts taxes
  let busT := sumInts (c.adults.map fun a => busTax a.selfEmployment)
  let divT := divR .halfUp (pos c.dividends * dividendRate) BP
  -- Ligj29/2023 neni3(19)(d), both 2025/2026: "tejkalojnë kapitalin e kontribuar në
  -- mjete monetare ose në natyrë"; neni24(3)(a): "të ardhurat nga dividentët 8%".
  -- ownCompanyLiquidationGain is proceeds less SHARE ACQUISITION PRICE (registry definition),
  -- which does not establish the statutory dividend surplus. The registry says this
  -- concept substitutes for dividends, not capitalGains; it does not identify a component
  -- of an independently declared capitalGains aggregate. Keep that aggregate as declared
  -- and mark the unresolved liquidation record uncomputed pending basis and allocation.
  -- Held official3/24 excerpts: owners/AL/sources/law29_2025_article3.txt (a4c62316b1871a664f95900f2891de8b8fc65250c6948bc07a8b58d9a6eaf527),
  -- law29_2026_article3.txt (1da0ad7e92a1c0026cd777c3b48f02d65fe341a72c98dc046e80f1f7bb5bc686);
  -- https://qbz.gov.al/eli/ligj/2023/03/30/29, dated2025-03-13/2026-01-30; rate/source hashes in ownal/FIXES.md.
  let liquidationInput : Int :=
    if c.year == 2025 || c.year == 2026 then
      match c.raw.getObjValAs? (Array Lean.Json) "adults" with
      | .ok adults => sumInts (adults.toList.map fun a =>
          match a.getObjValAs? Int "ownCompanyLiquidationGain" with
          | .ok amount => pos amount
          | .error _ => 0)
      | .error _ => 0
    else 0
  let invBase := pos c.interest + pos c.rentalIncome + pos c.capitalGains
  let invT := divR .halfUp (invBase * investmentRate) BP
  let adultsRaw := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let soc := sumInts (ws.zipIdx.map fun (w, i) =>
    let j := (adultsRaw[i]?).getD Lean.Json.null
    let mp := (j.getObjValAs? Int "monthsPaid").toOption.getD 0
    -- VKM 77/2015 Kreu III pika 4 (contracts of less than 87 hours a month: "13.9% dhe pjesa e të punësuarit 9.4%"): the employee's social insurance share is 9.4 %
    -- (employer 13.9 %) in place of 9.5 % (15 %): `adults[].alUnder87Hours`.
    let ss : Int := if (j.getObjValAs? Bool "alUnder87Hours").toOption.getD false then ssEmployeeUnder87 else ssEmployee
    if 1 ≤ mp && mp ≤ 12 && w > 0 then contribPaid w mp c.year ss else contribYear w c.year ss)
  let unsup :=
    (if liquidationInput > 0 then ["liquidation dividend uncomputed: ownCompanyLiquidationGain uses share acquisition price and does not identify a portion of capitalGains. Proceeds, owner-attributable contributed cash/in-kind capital and aggregate allocation are needed under Ligj29/2023 neni3(19)(d),24(3)(a). Declared investment aggregates retain their existing calculation."] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as both gross and net business income; employment-like self-employment (neni 12 (1) (ç)) and the self-employed's contributions not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: social-insurance pensions are not subject to the tax (neni 11 (a)); private pensions (neni 20) not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: neni 20 (1) private pension deduction and education expenses (neni 22 (2)) not modelled"] else []) ++
    (if c.adults.any (fun a => a.wages > 0 && a.wages < 12 * minWageFor c.year) then ["annual pay below twelve monthly minima is taken as wages earned in the periods actually worked at not less than the monthly minimum; actual payroll dates and monthly rounding reconciliation are not supplied"] else []) ++
    (if c.adults.any (fun a => a.wages > 0) then ["employee contributions: ordinary employment over 87 hours/month is assumed; for pay at or above twelve monthly minima, twelve equal paid months are assumed. Actual payroll dates and monthly pay distribution, short contracts, partial invalidity and technology-park consent conditions are not modelled (VKM 77/2015 I.1, II.3, III.3-5; Ligj 7703 neni 10; Ligj 10383 neni 7.5). Wage limits: Administrata Tatimore notice 14.01.2026, effective 1 January 2026 and explicitly recording the limit through 31.12.2025."] else [])
  Out.make c "AL" "ALL" (empT + busT + divT + invT) (employeeSocial := soc)
    (detail := [Out.d "employmentIncomeTax" empT, Out.d "businessIncomeTax" busT, Out.d "dividendTax" divT,
                Out.d "otherInvestmentTax" invT,
                Out.d "taxableIncome" (sumInts ((ws.zipIdx).map fun (w, i) =>
                  pos (w - personalDeduction w - (if i == idxTop then kids * childDeduction else 0)))),
                Out.dStr "note" "Ligj 29/2023: individual; personal deduction 600 000 / 420 000 / 360 000 by income (neni 22); 13 %/23 % (neni 24); dividends 8 %, other investment income 15 %"])
    (unsupported := unsup)

def country : Country :=
  { code := "AL", name := "Albania (tatimi mbi të ardhurat personale, sigurime)", currency := "ALL", year := "2025",
    compute := out }

end AlTax

-- B5 statute tests: begin (lekë; expected values by arithmetic from the anchored limit (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Ligj 29/2023 neni 69 (1) (dh) as amended by Ligj 9/2025: "me të ardhura bruto deri 14 milionë lekë në vit, norma e tatimit mbi të ardhurat 0%", via anchor anchor_AlTax_busZeroLimit; neni 24 (2): 15 % to 14 000 000 and 23 % above): business income 14 000 000 / 20 000 000 / 30 000 000
#guard AlTax.busTax 14000000 == 0
#guard AlTax.busTax 20000000 == 3480000
#guard AlTax.busTax 30000000 == 5780000
-- B5 statute tests: end

-- B6 statute tests: begin (lekë, 2026 households; expected values by arithmetic from the anchored rates (AlTax/Anchors.lean) and the quoted Ligj 29/2023 articles; not the model's output)
/- Neni 24 (3): dividends 8 %; every other investment income (interest, rent, gains) 15 %. No wages.
   dividends 1 000 000 -> 80 000; interest 1 000 000 -> 150 000; rent 1 000 000 + gains 1 000 000 -> 300 000. -/
-- provenance: statute (Ligj 29/2023 neni 24 (3) "të ardhurat nga dividentët 8%; çdo zë tjetër ... 15%", via anchors anchor_AlTax_dividendRate / anchor_AlTax_investmentRate)
#guard (AlTax.out { id := "b6", year := 2026, dividends := 1000000 }).incomeTax == 80000
#guard (AlTax.out { id := "b6", year := 2026, interest := 1000000 }).incomeTax == 150000
#guard (AlTax.out { id := "b6", year := 2026, rentalIncome := 1000000, capitalGains := 1000000 }).incomeTax == 300000
/- Neni 22 (1) (c), (ç): wages 2 000 000 (above 720 000): personal deduction 360 000; 48 000 for each child "më pak se
   18 vjeç". Taxable income: child aged 17: 2 000 000 - 360 000 - 48 000 = 1 592 000; child aged 18: 1 640 000. -/
-- provenance: statute (Ligj 29/2023 neni 22 (1) (ç) children under 18, via anchors anchor_AlTax_childAgeLimit / anchor_AlTax_childDeduction)
#guard (AlTax.out { id := "b6", year := 2026, adults := [{ wages := 2000000 }], children := [{ age := 17 }] }).detail.lookup "taxableIncome" == some (Lean.toJson (1592000 : Int))
#guard (AlTax.out { id := "b6", year := 2026, adults := [{ wages := 2000000 }], children := [{ age := 18 }] }).detail.lookup "taxableIncome" == some (Lean.toJson (1640000 : Int))
-- B6 statute tests: end

-- O3b literal pins: begin
-- provenance: statute (law/AL_vkm77.txt sha256 9adeac755338ae70, offset 22866, VKM 77/2015 Kreu III pika 4(a): "13.9% dhe pjesa e të punësuarit 9.4%"): employee share under 87 hours 940 bp
theorem anchor_AlTax_ssEmployeeUnder87_o3b : AlTax.ssEmployeeUnder87 = 940 := by decide
-- O3b literal pins: end
-- O3C literal pins: begin
-- provenance: statute (law/AL_vkm77.txt sha256 9adeac755338ae70, VKM 77/2015 III.3(a)-(b) "pjesa e të punësuarit 9.5%" + "1.7%"; minimum wage 2026 50 000, law/al_tatime_paga_min_max_2026_20261127.txt): pay 587 654 < 12 x 50 000 = 600 000, so the stated wages are the base month by month (no minimum): months 48 971/48 972, each halfUp(m x 1 120 / 10 000), sum 65 820 (with the twelve-month minimum it would be 12 x 5 600 = 67 200)
#guard AlTax.contribYear 587654 2026 == 65820
-- provenance: statute (same): pay 3 456 789 with monthsPaid 13 (outside 1..12) falls back to twelve equal months: each 288 065/288 066, social on the 186 416 maximum (x 9.5 %) + health on the whole month (x 1.7 %), halfUp per month, sum 271 284 (spread over 13 months it would be 288 990)
#guard (AlTax.out { id := "o3c", year := 2026, adults := [{ wages := 3456789 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("monthsPaid", 13)]])] }).employeeSocial == 271284
-- provenance: statute (same, annual pay below twelve monthly minima 12 x 50 000 = 600 000 in 2026): the note is given at 587 654 and not at 612 345
#guard (AlTax.out { id := "o3c", year := 2026, adults := [{ wages := 587654 }] }).unsupported.any (·.startsWith "annual pay below twelve") == true
#guard (AlTax.out { id := "o3c", year := 2026, adults := [{ wages := 612345 }] }).unsupported.any (·.startsWith "annual pay below twelve") == false
-- O3C literal pins: end
