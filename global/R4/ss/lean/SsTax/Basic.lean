import TaxKernel.World
import TaxKernel.WellFormed

/-!
# South Sudan: national personal income tax on wages, Taxation Act 2009 as amended, Financial Act 2024/2025
(tax year 1 July 2024 - 30 June 2025)

Authority: the national Government of the Republic of South Sudan (Juba). The Transitional Constitution 2011 lists
"national personal income tax" (art. 177(b)) and also "state personal income tax" (art. 179(d)) (Global law
`south-sudan/national/acts/constitution`); state taxes are not modelled. Year: the Financial Act for 2025/26 was not
reached (the National Revenue Authority's document server cms.nra.gov.ss answered 502); the latest accessible year,
2024/25, is modelled.

Sources (Internet Archive copies of the National Revenue Authority's uploads; files in `ss/law/`):
* Financial Act 2024/2025 (cms.nra.gov.ss/uploads/Financial_Act_2024_2025_464925c180.pdf, capture 2025-04-01, 165-page
  scan; the 2025-03-17 capture is cut at 5,242,880 bytes; OCR of pp. 1-45, rates checked against the OCR of the
  2023/24 Act's text layer, which prints the same table). s. 4(1): "Personal income tax is charged for the tax year
  2024/2025 on taxable income from wages and entrepreneurial Activities after standard allowable expenses of twenty
  percent (20%) and other expenses such as town rate, ground rate, etc. are deducted." s. 4(2): "the exemption level
  is raised to SSP 20,000 per month ... (a) Taxable incomes less than SSP 20,000 per month are not subject to tax ...
  (b) Taxable incomes ranging from 20,001 but does not exceed SSP 40,000 per month are charged at the rate of five
  percent (5%). (c) ... from SSP 40,001 but does not exceed SSP 57,000 per month ... ten percent (10%). (d) ... from
  SSP 57,001 but does not exceed SSP 90,000 are charged at the rate of fifteen percent (15%). (e) Taxable income from
  SSP 90,001 and above are charged at the rate of twenty percent (20%)." s. 5(2): "Employee pension contribution of up
  to five percent (5%) of gross wages to GRS approved funded pension scheme, shall be deducted from gross income."
* Financial Act 2023/2024 (capture 2025-05-14, text layer): the same s. 4 table, but its s. 4(1) says "charged for the
  tax year 2022/23" (FINDINGS).
Readings (FINDINGS F1, F2): the model applies each rate to the part of monthly taxable income in its bracket (input
`ssSlabReading: true` applies the bracket's rate to the whole monthly income, as the words "Taxable incomes ...
are charged at the rate of" can be read); the 20 % standard allowable expenses are applied to entrepreneurial income
only by default (`standard20OnWages: true` applies them to wages too). The employee pension deduction applies only to
members of a GRS-approved scheme (input `pensionMember: true`; the pension itself is reported).
-/

namespace SsTax
open TaxKernel

/-- Financial Act 2024/2025 s. 4(2), monthly, graduated reading. -/
def sched : Schedule := Schedule.ofList [(0, 0), (20000, 500), (40000, 1000), (57000, 1500), (90000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The FY 2024/25 slab reading: Schedule 1 exempts monthly income that does not exceed SSP 20,000. -/
def slabRate (m : Int) : Int :=
  if m < 20001 then 0 else if m ≤ 40000 then 500 else if m ≤ 57000 then 1000 else if m ≤ 90000 then 1500 else 2000

def pct (bp x : Int) : Int := divR .down (bp * x) BP

def taxMonth (slab : Bool) (m : Int) : Int :=
  if slab then pct (slabRate (pos m)) (pos m) else sched.tax Rule.unitDown (pos m)

def out (c : HouseholdLine) : Out :=
  let slab := (c.bool? "ssSlabReading").getD false
  /- Fixer 3, 2 Dec 2026 (X-2fd5f1db): s. 4(1) charges the tax "on taxable income from wages and entrepreneurial
  Activities after standard allowable expenses of twenty percent (20%)": the allowance is on both, so it is the default
  for wages too (`standard20OnWages: false` states the other reading). -/
  let std20 := (c.bool? "standard20OnWages").getD true
  let member := (c.bool? "pensionMember").getD false
  let monthBase (m : Int) : Int :=
    let p := if member then pct 500 m else 0
    let s := if std20 then pct 2000 m else 0
    pos (m - p - s)
  /- s. 4(1)-(2): entrepreneurial income is on the same monthly scale with the wages, after the 20 % standard expenses
  (X-7d6bf9d3). The pension deduction of s. 5(2) is on the gross wages only. -/
  let wageTax := sumInts (c.adults.map fun a =>
    if a.selfEmployment ≤ 0 then perPeriod 12 (fun m => taxMonth slab (monthBase (pos m))) (pos a.wages)
    else
      let wm := pos a.wages / 12
      perPeriod 12 (fun m =>
        let sm := pos (pos m - wm)
        taxMonth slab (monthBase (min wm (pos m)) + pos (sm - pct 2000 sm))) (pos a.wages + a.selfEmployment))
  /- s. 4(2)(f): "Rental income or investment income is taxed at the rate of twenty percent (20%) after deducting from
  gross rental income Standard allowance of twenty percent (20%)"; the 10 % withheld on dividends and interest
  (Schedule 1) is credited against it (Taxation Act s. 96 as reworded by the same Act), so the year's liability is the
  20 %. `rentalIncome` is read as the gross rent. -/
  let invTax := pct 2000 (pos c.interest + pos c.dividends) + pct 2000 (pos c.rentalIncome - pct 2000 (pos c.rentalIncome))
  let tax := wageTax + invTax
  let pen := if member then sumInts (c.adults.map fun a => perPeriod 12 (fun m => pct 500 (pos m)) (pos a.wages)) else 0
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["entrepreneurial income: on the monthly scale after the 20 % standard expenses (s. 4(1)-(2)); other expenses (town rate, ground rate) and losses not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["rental and investment income: 20 % (s. 4(2)(f)), rent after the 20 % standard allowance; the 10 % / 20 % withheld at source is a credit, not a further charge; other rental expenses (council levies, mortgage interest) not modelled"] else []) ++
    (if c.capitalGains ≠ 0 || (c.adults.map (·.pension)).any (· ≠ 0) then ["gains and pensions not modelled"] else [])
  Out.make c "SS" "SSP" tax (employeeSocial := pen)
    (detail := [Out.d "pit" tax,
      Out.d "investmentAndRentalTax" invTax, Out.dStr "reading" ((if slab then "slab" else "graduated") ++ (if std20 then "; 20 % standard expenses on wages" else "; no standard expenses on wages")),
      Out.dStr "year" "tax year 2024/25 (1 July 2024 - 30 June 2025), Financial Act 2024/2025",
      Out.dStr "note" "national PIT on monthly wages (s. 4(2)); state personal income taxes not modelled"])
    (unsupported := unsup ++ ["Financial Act 2025/2026 not reached: year 2024/25 modelled", "state personal income tax (Constitution art. 179(d)) not modelled",
      "wages paid evenly over 12 months (monthly brackets)"])

def country : Country := { code := "SS", name := "South Sudan (Taxation Act 2009, Financial Act 2024/25)", currency := "SSP", year := "2024/25", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Graduated reading, hand-computed: 100,000 SSP a month: 1,000 + 1,700 + 4,950 + 2,000 = 9,650. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxMonth false 100000 = 9650
/- The slab reading makes the tax jump at each bracket edge: 40,000 -> 2,000; 40,001 -> 4,000.1 (notch of 2,000). -/
#guard taxMonth true 40000 = 2000 ∧ taxMonth true 40001 = 4000
#guard taxMonth true 90000 = 13500 ∧ taxMonth true 90001 = 18000


/- Financial Act 2024/25 s. 4(2) and Sch. 1 (law/fa2425_ocr1-45_20261213.txt): "exemption level is raised to SSP 20,000 per month";
   "Taxable incomes ranging from 20,001" (5 %) ... "SSP 57,001" (15 %) ... "SSP 90,001" (20 %). Slab reading: 20,000 -> 0;
   20,001 x 5 % = 1,000.05 -> 1,000; 57,000 x 10 % = 5,700; 57,001 x 15 % = 8,550.15 -> 8,550. -/
-- provenance: statute (Financial Act 2024/25 s. 4(2), monthly brackets)
#guard taxMonth true 20000 = 0 ∧ taxMonth true 20001 = 1000
#guard taxMonth true 57000 = 5700 ∧ taxMonth true 57001 = 8550
/- s. 5(2): "five percent (5%) of gross wages to GRS approved funded pension scheme". Wages 1,234,567 a year paid over 12
   months: 7 months of 102,881 and 5 of 102,880; 5 % of each = 5,144.05 / 5,144.0 -> 5,144; 12 x 5,144 = 61,728. Income tax
   (graduated, 5 % pension and 20 % standard expenses deducted): base 102,881 - 5,144 - 20,576 = 77,161 -> 1,000 + 1,700 +
   (77,161 - 57,000) x 15 % = 3,024.15 -> 5,724; base 102,880 - 5,144 - 20,576 = 77,160 -> 5,724; 12 x 5,724 = 68,688. -/
-- provenance: statute (Financial Act 2024/25 ss. 4(1)-(2), 5(2))
#guard (out { id := "p", adults := [{ wages := 1234567 }], raw := Lean.Json.mkObj [("pensionMember", Lean.Json.bool true)] }).employeeSocial = 61728
#guard (out { id := "p", adults := [{ wages := 1234567 }], raw := Lean.Json.mkObj [("pensionMember", Lean.Json.bool true)] }).incomeTax = 68688
/- Wages 600,000 with 634,567 entrepreneurial income (total 1,234,567 over 12 months; wages 50,000 a month): month of 102,881:
   wages 50,000 - 2,500 - 10,000 = 37,500, other 52,881 - 10,576 = 42,305, base 79,805 -> 1,000 + 1,700 + 22,805 x 15 % = 3,420.75
   -> 6,120; month of 102,880: other 52,880 - 10,576 = 42,304, base 79,804 -> 6,120; 12 x 6,120 = 73,440. -/
-- provenance: statute (Financial Act 2024/25 ss. 4(1)-(2), 5(2))
#guard (out { id := "q", adults := [{ wages := 600000, selfEmployment := 634567 }], raw := Lean.Json.mkObj [("pensionMember", Lean.Json.bool true)] }).incomeTax = 73440

/-- Anchor: s. 4(2) graduated scale (bp). -/
-- provenance: statute (Financial Act 2024/25 s. 4(2))
theorem sched_anchor : sched = Schedule.ofList [(0, 0), (20000, 500), (40000, 1000), (57000, 1500), (90000, 2000)] := rfl
-- provenance: statute (Financial Act 2024/25 s. 4(2) and Sch. 1, slab reading)
theorem slabRate_anchor : slabRate 20000 = 0 ∧ slabRate 20001 = 500 ∧ slabRate 40000 = 500 ∧ slabRate 40001 = 1000 ∧
    slabRate 57000 = 1000 ∧ slabRate 57001 = 1500 ∧ slabRate 90000 = 1500 ∧ slabRate 90001 = 2000 := by decide

end SsTax
