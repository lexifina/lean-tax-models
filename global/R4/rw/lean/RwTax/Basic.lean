import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Rwanda: tax on employment income, Law n° 027/2022 of 20/10/2022 establishing taxes on income, tax period 2025

Sources (amategeko.gov.rw, the Rwanda Law Reform Commission's legal portal, official PDFs of the Official Gazette via
its API `apis.amategeko.gov.rw/v1/site/documents-files/<id>` -> `file_url`; files in `rw/law/`):
* Law n° 027/2022 (O.G. n° Special of 28/10/2022; `law027_2022.pdf`, file 4482). Art. 56 (withholding tax on
  employment income), "Table 2: From the second year after the commencement of this law": "Monthly Taxable Income in
  Rwandan francs (FRW) | From 0 To 60,000 | 0% | 60,001 100,000 | 10% | 100,001 200,000 | 20% | 200,001 More | 30%";
  "This Law comes into force on the date of its publication" (28/10/2022), so Table 2 governs 2025. Art. 15:
  employment income includes all payments; art. 16 2° excludes "contributions made by the employer for the employee to
  the public institution in charge of social security"; no article deducts the employee's own contribution.
* Law n° 051/2023 (`law051_2023.pdf`: corporate income tax rate only) and Law n° 014/2025 of 27/05/2025
  (`law014_2025.pdf`: arts. 37, 50, exemptions, digital services, winnings) do not amend art. 56.
* Presidential Order n° 086/01 of 12/12/2024 (O.G. n° Special of 13/12/2024; `po086_2024_pension.pdf`) art. 1: "The
  rate of contribution under the mandatory pension scheme is fixed at the following percentage of the remuneration
  subject to contribution: (a) from 1st January 2025: 12%"; it repeals P.O. n° 009/01 of 10/05/2016 (6 %, 3 % each).
* Law n° 05/2015 of 30/03/2015 governing the organization of pension schemes (`law05_2015.pdf`) art. 8: "The employer
  and the employee shall contribute equally to the pension scheme": employee share 6 % in 2025.
Employee maternity and community health contributions are implemented in the W5 section below.
Their separate amounts are included in employeeSocial and exposed in detail.
-/

/-!
W5 pattern A (2026-11-20; amategeko.gov.rw API, gazette PDFs in `rw/law/w5/`):
* Law n° 003/2016 of 30/03/2016 establishing the maternity leave benefits scheme (O.G. n° Special of 20/04/2016)
  art. 7: "The contribution for maternity leave benefits is equal to zero point six percent (0.6%) of the salary to
  which the contribution is subscribed. The employer and the employee each contributes zero point three percent (0.3%)";
  art. 6: the contribution "is based on the gross salary". Law n° 049/2024 amends arts. 2, 5, 11-13 and inserts art. 9 bis (rate kept; official file 6113).
* Prime Minister's Order n° 105/03 of 30/09/2020 related to the CBHI scheme contributions (O.G. n° Special of
  01/10/2020) art. 5: "The contribution of an employee in a State organ and the contribution of an employee in private
  sector is zero point five percent (0.5%) of the net salary of the employee". Replaced only by P.M.O. n° 001/03 of
  16/02/2026 (in force on publication, O.G. 23/02/2026; same 0,5 %), so the 2020 Order governs 2025. "Net salary" is
  not defined in the Order: read as gross salary less PAYE and the employee's pension and maternity contributions.
Neither is deducted for PAYE (art. 56 taxes gross employment income; no deduction article). Input `"w5Contrib": false`
drops both.
-/

namespace RwTax
open TaxKernel

/-- Art. 56 Table 2, monthly. -/
def sched : Schedule := Schedule.ofList [(0, 0), (60000, 1000), (100000, 2000), (200000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- P.O. 086/01 art. 1 (12 % from 1 January 2025) shared equally (Law 05/2015 art. 8). -/
def pensionEmployee : Int := 600

-- Law 027/2022 art. 56: « Umusoro usoreshwa ku kwezi » (monthly taxable income).
-- Nearest whole-franc monthly presentation is a convention; art. 56 states the rates.
def payeMonth (m : Int) : Int := sched.tax { mode := .halfUp } (pos m)

-- Art. 56 Table 2 on each equal monthly salary, both 2025 and 2026.
-- Keep fractional monthly gross through the tariff; round the monthly tax before summing.
def payeAnnual (w : Int) : Int :=
  12 * divR .halfUp ((sched.mapLo (fun lo => 12 * lo)).ticks (pos w)) (12 * BP)
def pensionMonth (m : Int) : Int := divR .down (pensionEmployee * pos m) BP

/-- Law 003/2016 art. 7: employee 0.3 % of gross salary. -/
def maternityMonth (m : Int) : Int := divR .down (30 * pos m) BP
/-- P.M.O. 105/03 of 2020 art. 5: 0.5 % of net salary (gross - PAYE - pension - maternity). -/
def cbhiMonth (m : Int) : Int := divR .down (50 * pos (m - payeMonth m - pensionMonth m - maternityMonth m)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard maternityMonth 300000 = 900 ∧ cbhiMonth 300000 = 1135   -- net 300,000 - 54,000 - 18,000 - 900 = 227,100

-- Law 048/2023 arts. 39, 42-43, OG Special 14/09/2023; fixed schedule for 2025 and 2026.
-- Official: https://www.rra.gov.rw/fileadmin/user_upload/LAW_about_sources_of_revenues_for_decentralized_entities.pdf
-- Held owners/RW/Law048_2023_RRA.pdf; SHA256 f231d166635543ff4d36d4d157fd19d0fc942ebe47793364b129c3e1eb51ad45.
-- Art. 42(a): « 0% ku nyungu z'ubukode ku mwaka ... 180.000 ».
-- Art. 42(b): « 20% ku nyungu z'ubukode ku mwaka ... 180.001 ... 1.000.000 ».
-- Art. 42(c): « 30% ku nyungu z'ubukode ku mwaka ... ziri hejuru ... 1.000.000 ».
-- Art. 43(1): « hamaze kuvanwa 50% ku nyungu mbumbe ».
-- baseTwice is twice taxable rent: 360000 = 2 * 180000, 2000000 = 2 * 1000000; 200 = 2 * 100.
def rentalDue (baseTwice : Nat) : Nat :=
  ((min baseTwice 2000000 - 360000) * 20 + (baseTwice - 2000000) * 30) / 200

-- provenance: statute (Law n° 048/2023 arts 42-43: gross 3,456,789 -> taxable 50 % = 1,728,394.5; 20 % x (1,000,000 - 180,000) = 164,000; 30 % x 728,394.5 = 218,518.35; total 382,518.35 -> 382,518)
#guard rentalDue 3456789 = 382518
-- provenance: statute (Law n° 048/2023 arts 42-43: gross 1,234,567 -> taxable 617,283.5; 20 % x 437,283.5 = 87,456.7 -> 87,456; gross 359,999 -> taxable 179,999.5 <= 180,000 -> 0)
#guard rentalDue 1234567 = 87456 ∧ rentalDue 359999 = 0

def rentalScope : String :=
  "RW scalar rentalIncome means annual gross Rwanda immovable-property rent attributable to the sole adult, with no additional bank-interest claim. Set rentalIncomeIsGrossRwandaImmovable=false for another scope; use complete global property records for multiple owners or eligible interest."

-- Country input mapping: cmp/shared/CONTRACT.md permits country-specific mappings.
-- The optional declaration selects the ordinary art. 39 profile; malformed declarations decline it.
def ordinaryRental (c : HouseholdLine) : Bool :=
  let key := "rentalIncomeIsGrossRwandaImmovable"
  let declared := (c.bool? key).getD (!(c.raw.getObjVal? key).isOk)
  let noDetails := ["assets", "incomes"].all fun field =>
    match c.raw.getObjVal? field with
    | .error _ => true
    | .ok (.arr items) => items.isEmpty
    | .ok _ => false
  let interestKey := "documentedRentalBankInterestPaid"
  let noInterest := !(c.raw.getObjVal? interestKey).isOk || c.int? interestKey == some 0
  c.adults.length == 1 && decide (0 ≤ c.rentalIncome) && declared && noDetails && noInterest

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let tax := sumInts (c.adults.map fun a => payeAnnual a.wages)
  -- Law 003/2016 arts. 6-7: « salaire brut », « zéro point trois pour cent (0,3%) »;
  -- Law 05/2015 art. 8 / P.O. 086/01 art. 1: equal pension shares, unchanged for 2025-2026.
  -- Preserve fractional contributions until the annual integer output; monthly remittance
  -- does not require discarding a fractional franc twelve times.
  let mat := if w5 then sumInts (c.adults.map fun a => divR .down (30 * pos a.wages) BP) else 0
  -- P.M.O. 105/03 art. 5 (2025), P.M.O. 001/03 art. 5 (2026): same net-salary rate.
  -- Retain pension/maternity fractions in the existing net-salary base as well.
  let cbhi := if w5 then sumInts (c.adults.map fun a =>
    let gross := pos a.wages
    let paye := payeAnnual gross
    let netScaled := BP * (gross - paye) - (pensionEmployee + 30) * gross
    divR .down (50 * pos netScaled) (BP * BP)) else 0
  let pen := sumInts (c.adults.map fun a => divR .down (pensionEmployee * pos a.wages) BP)
  let rentalProfile := ordinaryRental c
  let rentalTax := if rentalProfile then Int.ofNat (rentalDue c.rentalIncome.toNat) else 0
  let rentalDetails := if c.rentalIncome != 0 then
    [Out.d "rentalImmovableIncomeTax" rentalTax] ++
      (if rentalProfile then [Out.dStr "rentalInputScope" rentalScope] else []) else []
  let unsup :=
    -- Law 027/2022 art. 14: « hakurikijwe imbonerahamwe zikurikira » (annual tariff).
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business profits (Law 027/2022 art. 14 annual tables) not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.capitalGains ≠ 0 then ["investment income not modelled"] else []) ++
    -- Law 027/2022 art. 42: machinery/equipment; Law 048/2023 arts. 39–40: immovables in Rwanda.
    (if c.rentalIncome ≠ 0 && !rentalProfile then ["Rental aggregate not assessed: Law 027/2022 art. 42 concerns machinery and equipment in Rwanda; Law 048/2023 arts. 39–40 concerns immovable property in Rwanda. Property type, situs and receipts by owner are required; the global property interface assesses qualifying immovable-property rent."] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions (exempt from the public institution, art. 16 3°) not modelled"] else [])
  Out.make c "RW" "RWF" tax (localIncomeTax := rentalTax) (employeeSocial := pen + mat + cbhi)
    (detail := [Out.d "paye" tax, Out.d "pensionEmployee" pen, Out.d "maternityEmployee" mat, Out.d "cbhiEmployee" cbhi,
      -- Law 027/2022 art. 56 Table 2: « Umusoro usoreshwa ku kwezi ».
      Out.dStr "note" "Monthly PAYE uses gross employment income (Law 027/2022 art. 56 Table 2). employeeSocial sums the pensionEmployee, maternityEmployee and cbhiEmployee detail amounts."] ++ rentalDetails)
    (unsupported := unsup ++ ["wages paid evenly over 12 months (the tax is withheld monthly, art. 56; annual declaration rules not modelled)"])

def country : Country := { code := "RW", name := "Rwanda (Law 027/2022)", currency := "RWF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: 300,000 a month: 4,000 + 20,000 + 30,000 = 54,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard payeMonth 300000 = 54000
#guard payeMonth 60000 = 0 ∧ payeMonth 100000 = 4000 ∧ payeMonth 200000 = 24000
/- Monthly tax without annual reconciliation: 3,600,000 a year paid evenly costs 12 x 54,000 = 648,000; in one month
   1,044,000 (30 % of everything above 200,000 plus 24,000). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 12 * payeMonth 300000 = 648000 ∧ payeMonth 3600000 = 1044000

end RwTax

-- B6 statute tests: begin (francs, 2026; expected values by arithmetic from the anchored rate (RwTax/Anchors.lean) and the quoted provisions; not the model's output)
/- P.O. 086/01 art. 1: pension contribution 12 % from 1 January 2025, shared equally (Law 05/2015 art. 8): employee 6 %.
   monthly pay 100 000: 6 000; annual pay 1 200 000: 72 000 (detail pensionEmployee). -/
-- provenance: statute (P.O. 086/01 art. 1, Law 05/2015 art. 8, via anchor anchor_RwTax_pensionEmployee)
#guard RwTax.pensionMonth 100000 == 6000
#guard (RwTax.out { id := "r", year := 2026, adults := [{ wages := 1200000 }] }).detail.lookup "pensionEmployee" == some (Lean.toJson (72000 : Int))
-- B6 statute tests: end
