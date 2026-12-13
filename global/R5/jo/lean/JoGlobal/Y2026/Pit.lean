import JoTax.Basic
import JoTax.InterestPayer
import TaxKernel.WellFormed

/-! # Jordan 2026: income tax of a resident individual and the employee social security contribution

Income Tax Law 34/2014: ISTD's consolidated text served 2026-11-20 (last amending law noted 38/2018) gives art. 9 (a)
9,000 + 9,000, art. 11 (a) brackets and the national contribution as the 1.x model; no amending income tax law of
2025-26 found (research jo.json pit, reviewer D; undated consolidation: B). Social Security Law 1/2014 art. 20 (ب):
the indexed wage ceiling is 3,733 JOD a month for 2026 (SSC announcement, A; 3,668 for 2025). `out26` is the 1.x
`JoTax.out` with that ceiling (the employee SSC is not deducted from taxable income in the 1.x, so only
`employeeSocial` moves). Builder 3 (fifth session). -/

/- Jordan owner ownjo: a household with one adult assigns all household rental income to that adult.
ITL34/2014 amended38/2018 art3(a)(6): "الدخل من تأجير عقارات واقعة في المملكة والدخل من الخلو والمفتاحية".
No spouse exists to take the second half; the two-adult allocation convention is retained. Both2025/2026.
Held official ISTD Arabic page1, captured2026-11-20/footer2026-11-16:
https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل;SHA256087138529bea8edacb2d02ab109f2477a4d7129717be57c748d03e685f92eac4. -/

namespace JoGlobal.Y2026.Pit
open TaxKernel JoTax

/-- Income Tax Law 34/2014 (am. 38/2018) art. 12(a)(2): interest "المدفوع لأي شخص من البنوك والشركات المالية في المملكة
بنسبة (5%) للشخص الطبيعي", a final tax; integer division keeps the existing rounding down. -/
def joBankInterestPct : Int := 5

def joBankInterestWht (interest : Int) : Int := pos interest * joBankInterestPct / 100

/-- The employee old-age + unemployment share (7.5 %) on wages up to the 2026 ceiling 3,733 a month. -/
def ssc2026 : Contribution := Contribution.flatCapped "SSC old age + unemployment" 750 (12 * 3733)

-- provenance: property (well-formedness of the parameter record)
theorem ssc2026_valid : TaxKernel.Contribution.wf ssc2026 = true := by decide

def out26 (c : HouseholdLine) : Out :=
  let rent := c.rentalIncome
  let (ordinaryInterest1, ordinaryInterest2) := JoTax.InterestPayer.ordinaryShares c
  let g1 := grossOf c.adult1 (if c.adult2?.isSome then half1 rent else rent) + ordinaryInterest1
  let g2 := (match c.adult2? with | some a => grossOf a (half2 rent) | none => 0) + ordinaryInterest2
  let (e1, e2) := exemptions c g1 g2
  -- art. 9 (ج): an unused exemption of one spouse passes to the other (total within 23,000)
  let u1 := pos (e1 - g1)
  let u2 := pos (e2 - g2)
  let ti1 := pos (g1 - e1 - (if c.isCouple then u2 else 0))
  let ti2 := if c.isCouple then pos (g2 - e2 - u1) else 0
  let tax := taxOn ti1 + taxOn ti2
  let nc := nationalContribution ti1 + nationalContribution ti2
  let intTax := joBankInterestWht (JoTax.InterestPayer.finalAmount c)
  let w5 := (c.bool? "w5Contrib").getD true
  let ss := sumInts (c.adults.map fun a => (if w5 then ssc2026 else ssc).amount a.wages)
  Out.make c "JO" "JOD" (tax + intTax) (surtaxes := [("nationalContribution", nc)]) (employeeSocial := ss)
    (detail := [Out.d "taxableIncome" (ti1 + ti2), Out.d "taxOnTaxable" tax, Out.d "interestFinalWHT" intTax,
      Out.d "exemptions" (e1 + e2)])
    (unsupported := ["art. 9 (أ) (3) expense exemptions (up to 1,000 + 1,000 + 3,000 against invoices) not claimed",
      "SSC wage ceiling: 2026 indexed 3,733 JOD/month (SSC statement on the 2026 ceiling); historical caps under art. 20 (ج) not modelled; qualifying coverage dates and prior wage bases require verified facts",
      "rental income taken gross (expenses not modelled); dividends of excepted sectors (banks, telecoms …) not separated",
      "self-employed social security (voluntary/optional schemes) not modelled"] ++ JoTax.InterestPayer.notes c)

def k26 : Country :=
  { JoTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax Law 34/2014 arts. 9, 11 and national contribution as in ISTD's consolidated text served 2026-11-20, no 2025-26 amending law (B, reviewer D); SSL art. 20 (ب) ceiling 3,733 JOD a month for 2026 (SSC announcement, A); Y2026/Pit.lean (builder 3)"

/- 100,000 of wages: 7.5 % x 44,796 = 3,359.70 in 2026; 7.5 % x 44,016 = 3,301.20 in 2025; below the ceiling equal. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssc2026.amount 100000 = 3359 ∧ ssc2025.amount 100000 = 3301
#guard ssc2026.amount 30000 = ssc2025.amount 30000
def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 100000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).employeeSocial = 3359 ∧ (JoTax.country.computeWith [] hHi).employeeSocial = 3301
#guard (k26.computeWith [] hHi).incomeTax = (JoTax.country.computeWith [] hHi).incomeTax

-- provenance: statute (ITL 34/2014 art. 12(a)(2): bank interest to a natural person "(5%)")
-- 12 345 x 5 % = 617.25 -> 617; 40 000 x 5 % = 2 000; a negative amount gives 0.
#guard joBankInterestPct == 5
#guard joBankInterestWht 12345 == 617
#guard joBankInterestWht 40000 == 2000
#guard joBankInterestWht (-500) == 0

end JoGlobal.Y2026.Pit
