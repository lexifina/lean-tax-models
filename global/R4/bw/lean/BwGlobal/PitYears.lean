import BwTax.Basic
import TaxKernel.Global2.MultiYear
import TaxKernel.WellFormed

/-!
# Botswana: resident ordinary-income rate schedule for tax year 2025/26

Income Tax Act Cap.52:01 s.59(1): "tax shall be charged on the taxable income
for each tax year at the relevant rates specified in the Eighth Schedule".
BURS Tax Table and Guidance Notes, effective 1 July 2026, Part V p.178,
"RATES FOR TAX YEARS 2020/2021 TO 2025/2026", "RESIDENT INDIVIDUALS", Table I:
"0 ... 48 000 ... Nil";
"48 001 ... 84 000 ... 0 + 5% of excess over P48 000";
"84 001 ... 120 000 ... 1 800 + 12.5% of excess over P84 000";
"120 001 ... 156 000 ... 6 300 + 18.75% of excess over P120 000";
"156 001 and above ... 13 050 + 25% of excess over P156 000".
URL: https://www.burs.org.bw/index.php/tax/tax-downloads?download=953:tax-table-2026
PDF SHA256: ea2702b714cc07540df5f0e153096a8c8fbcc5ac7c01e9f8d852f1a571aa64ff.

Income Tax Act13/2026 s.144(a): "the repealed Act shall continue to apply to
tax years prior to the tax year in which this Act comes into operation".
The 2026/27 dated model retains BwTax.out and Schedule1 PartI para1, including
"400,001 and above ... 74,050 +27.5 per cent of excess over P400,000".
URL: https://www.burs.org.bw/index.php/tax/tax-laws-2026?download=954:income-tax-act-amendment-2026
Version: Gazette1July2026; PDF SHA256:
8fb24f6a111dd07ad858c3fa36c814695797715a49f368b08051f0266672aede.

Income Tax Act Cap. 52:01 s. 39(3): "Subject to this Act, where such assessable
income accrues in respect of more than one source of gross income, the
expenditure incurred by that person and any other deductions to which he or she
may be entitled under this Part in relation to each such source shall be
deducted only from that part of the assessable income which accrues from that
source." Section 46(1)-(2): assessed business losses are carried forward against
chargeable income from a business in subsequent tax years (up to 5 years, except
farming, mining or prospecting).
URL: https://www.burs.org.bw/?option=com_phocadownload&view=category&download=18:cap-52-01-income-tax-act-&id=73:revenue-laws&Itemid=156
PDF SHA256: f102e95d1c1fba3305008e5e6808eacf0af5b9f541b61183dd68ed4ef55d1ff7.

Domain: resident individuals, ordinary taxable income, national Botswana.
Each ordinary income source (employment, business/self-employment, pension,
rental) is floored at zero so a loss in one source does not reduce another
source's assessable income (Cap. 52:01 s. 39(3)). Multi-year business loss
carry-forward (s. 46), the s. 48 farming-loss election, pension-fund approval,
old s.51(3) exceptions and exclusion of investment income from its deduction
base are not fully represented.2025/26 net aggregate gains and investment
withholding figures have not been refreshed; their existing lines are retained
and explicitly marked below. No nonresident or special payroll directive rule.
-/

namespace BwGlobal.PitYears
open TaxKernel TaxKernel.Global

def sched25 : Schedule :=
  Schedule.ofList [(0,0), (48000,500), (84000,1250), (120000,1875), (156000,2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched25_valid : TaxKernel.Schedule.wf sched25 = true := by decide

def out25 (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n == 1 then x else if i == 0 then half1 x else half2 x
  let incomes := (c.adults.zip (List.range c.adults.length)).map fun (a,i) =>
    BwTax.personTI (pos a.wages + pos a.selfEmployment + pos a.pension + pos (share c.rentalIncome i))
      (share c.pensionContributions i)
  let it := sumInts (incomes.map fun ti => sched25.tax Rule.unitDown (pos ti))
  let before := BwTax.out c
  { before with
    incomeTax := it,
    detail := before.detail.filter (fun p => p.1 != "taxableIncome" && p.1 != "taxBeforeCredits" && p.1 != "note") ++
      [Out.d "taxableIncome" (sumInts incomes), Out.d "taxBeforeCredits" it,
       Out.dStr "note" "2025/26 resident ordinary-income rates: Cap.52:01 s.59; BURS Tax Table 2026 Part V p178"],
    unsupported := ["2025/26 net aggregate gain and aggregate investment withholding figures not refreshed from current law; existing lines retained",
      "resident individuals only; special payroll directives and pension-fund approval/exceptions not fully represented"] }

def country25 : Country :=
  { BwTax.country with
    name := "Botswana (resident ordinary income, tax year 2025/26)",
    year := "2025/26", compute := out25, computeWith := fun _ c => out25 c }

def country : Country :=
  { BwTax.country with
    name := "Botswana (tax years 2025/26 and 2026/27)",
    year := "2025/26, 2026/27",
    compute := fun c => if c.year == 2025 then out25 c else BwTax.out c,
    computeWith := fun _ c => if c.year == 2025 then out25 c else BwTax.out c }

def legacyMain (args : List String) : IO UInt32 := worldMain country args

/-- The global 2025 key uses its own rate schedule; the separate 2026 model is retained. -/
def dated (d : DatedModel) : DatedModel :=
  { d with base := { d.base with pit := fun args c => (country25.computeWith args c).toJson } }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out25 { id := "g1", year := 2025, adults := [{ wages := 54600, selfEmployment := -15600 }] }).incomeTax == 330
#guard (out25 { id := "g2", year := 2025, adults := [{ wages := 179400, selfEmployment := -62400 }, { wages := 117000 }] }).incomeTax == 24825

end BwGlobal.PitYears
