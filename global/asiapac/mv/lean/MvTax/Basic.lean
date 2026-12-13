import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Maldives: income tax of a resident individual, tax year 2025 (calendar year)

Access tier A. Statute: ޤާނޫނު ނަންބަރު 25/2019 (އާމްދަނީން ޓެކްސް ނެގުމުގެ ޤާނޫނު, Income Tax Act), in the consolidation
with the first amendment (ޤާނޫނު ނަންބަރު 15/2021), in force from 20 July 2021 until the consolidation with the second
amendment (Law 11/2026) of 31 August 2026: mvlaw.gov.mv/en/legislations/294/consolidations/1313 (Attorney General's
Office; page saved `mv/law/mvlaw294_1313.html`, sha256 691b23f2...; Global law `maldives/national/acts/law-294` holds only
the 2026 consolidation, whose s. 7 table is identical, checked). Pension: ޤާނޫނު ނަންބަރު 8/2009 (Maldives Pension Act)
s. on contributions, unamended paragraph (mvlaw legislation 113; Global law law-113). Dhivehi text read directly; every
amount below is printed in the act in digits and words.
-/

namespace MvTax
open TaxKernel

def roundR : Rule := { mode := .halfUp }

/-- s. 7 (ހ) (ފަރުދުންގެ ޓެކްސް ރޭޓު, individuals' tax rates): "720,000 (ހަތް ލައްކަ ވިހި ހާސް) ރުފިޔާ ނުވަތަ އެއަށްވުރެ
ކުޑަ 0%"; above 720,000 to 1,200,000 "5.5%"; above 1,200,000 to 1,800,000 "8%"; above 1,800,000 to 2,400,000 "12%";
above 2,400,000 "15%"; s. 7 (ށ): the tax is the sum over the brackets. -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (720000, 550), (1200000, 800), (1800000, 1200), (2400000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- s. 54 (ހ): the employer's monthly withholding table (60,000 / 100,000 / 150,000 / 200,000 a month, same rates) is the
annual table divided by 12: checked. -/
def monthly : Schedule := Schedule.ofList [(0, 0), (60000, 550), (100000, 800), (150000, 1200), (200000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem monthly_valid : TaxKernel.Schedule.wf monthly = true := by decide
-- provenance: official-example (cited, unverified)
#guard [720000, 960000, 1200000, 1500000, 1800000, 2400000, 3000000].all fun y => monthly.ticks (y / 12) * 12 == sched.ticks y

/-- s. 12 (ޅ)(2): interest (other than listed securities) exempt "ޖުމްލަ 5,000 (ފަސް ހާސް) ރުފިޔާއާ ހަމައަށް" (up to
5,000 in a period); s. 12 (ހ): dividends from a resident company exempt; s. 12 (ދ): pensions under the Pension Act
exempt. s. 19: contributions to the Maldives Retirement Pension Scheme are deductible. -/
def interestExempt : Int := 5000

/-- Pension Act 8/2009 (unamended paragraph): "ޕެންޝަނަބަލް ވޭޖްގެ މަދުވެގެން %7 އެމުވައްޒަފަކު" (at least 7 % of the
pensionable wage by the employee), for employees aged 16 to 65. Pensionable wage read as wages. -/
def pensionRate : Int := 700

structure PersonOut where
  ti : Int
  tax : Int
  pens : Int

def person (age : Nat) (wages se rent interest : Int) (donation wealthZakat : Int) (paid : Option Int)
    (otherIncome : Int := 0) : PersonOut :=
  let pens := paid.getD (if age ≥ 16 && age < 65 then divR .halfUp (pensionRate * pos wages) BP else 0)
  let ti := pos (wages + se + rent + pos (interest - interestExempt) + otherIncome - pens - donation - wealthZakat)
  { ti, tax := sched.tax roundR ti, pens }

def computeWithReceiptIncome (c : HouseholdLine) (gains dividends interest pensions royalties rent business : Option (List Int)) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    let adult := ((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null
    let amount := TaxKernel.K.«mvPensionPaid».int adult (-1)
    let paid := if amount ≥ 0 then some amount else none
    let ordinaryInterest := (interest.bind fun amounts => amounts[i]?).getD (share c.interest i)
    let receiptAmount (amounts : Option (List Int)) := (amounts.bind fun entries => entries[i]?).getD 0
    person a.age a.wages (a.selfEmployment + receiptAmount business) (share c.rentalIncome i + receiptAmount rent) ordinaryInterest
      (if i = 0 then c.charitable else 0) (pos (TaxKernel.K.«mvWealthZakatPaid».int adult)) paid
      (receiptAmount gains + receiptAmount dividends + receiptAmount pensions + receiptAmount royalties)
  Out.make c "MV" "MVR" (sumInts (rs.map (·.tax))) (employeeSocial := sumInts (rs.map (·.pens)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.ti)))] ++
      (gains.toList.map fun amounts => Out.d "taxableCapitalGains" (sumInts amounts)) ++
      (dividends.toList.map fun amounts => Out.d "taxableForeignDividends" (sumInts amounts)) ++
      (interest.toList.map fun amounts => Out.d "taxableInterest" (sumInts (amounts.map fun amount => pos (amount - interestExempt)))) ++
      (pensions.toList.map fun amounts => Out.d "taxablePension" (sumInts amounts)) ++
      (royalties.toList.map fun amounts => Out.d "taxableRoyalties" (sumInts amounts)) ++
      (rent.toList.map fun amounts => Out.d "taxableRentReceipts" (sumInts amounts)) ++
      (business.toList.map fun profits => Out.d "taxableBusinessReceipts" (sumInts profits)))
    (unsupported := ["dividends from resident companies exempt (s. 12 (ހ)); pensions under the Pension Act exempt (s. 12 (ދ))",
      (if gains.isSome then "charitable donations deducted in full (the s. 19 cap is not modelled)" else
        "capital gains (ss. 30-34) not modelled; charitable donations deducted in full (the s. 19 cap is not modelled)"),
      "pension contribution applies to Maldivian employees under the Pension Act; expatriate coverage not modelled"])

def compute (c : HouseholdLine) : Out := computeWithReceiptIncome c none none none none none none none

def country : Country :=
  { code := "MV", name := "Maldives (tax year 2025)", currency := "MVR", year := "2025", compute := compute }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: statute (Pension Act s. 14 (ހ) «%7», ages «16 އަހަރާއި 65 އަހަރާ ދެމެދުގެ»; ITA s. 12 interest exempt «5,000 (ފަސް ހާސް)»: wages 1,234,567 x 7 % = 86,419.69 -> 86,420 half-up; ti 1,234,567 + (12,345 - 5,000) - 86,420 = 1,155,492; age 15 and 65: no contribution)
#guard (person 30 1234567 0 0 12345 0 0 none).pens == 86420
#guard (person 30 1234567 0 0 12345 0 0 none).ti == 1155492
#guard (person 16 1234567 0 0 0 0 0 none).pens == 86420 && (person 64 1234567 0 0 0 0 0 none).pens == 86420
#guard (person 15 1234567 0 0 0 0 0 none).pens == 0 && (person 65 1234567 0 0 0 0 0 none).pens == 0

end MvTax
