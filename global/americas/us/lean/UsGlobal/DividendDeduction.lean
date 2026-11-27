import TaxKernel.Global2
import UsGlobal.Corporate
/-!
26 USC243(a),(c), 246(b)(1)-(3); official GPO 2024 Code, IRS Publication542
(Rev. January2024), checked against Pub.L.119-21 (2025). Sources and hashes in
XK1/sources/manifest.jsonl. Fixed percentage rule used for 2025 and 2026.
246(b)(1): deductions "shall not exceed the percentage ... of the taxable
income computed without regard to ... sections172,199A,243(a)(1) ... 245 ...250".
246(b)(2): limitation "shall not apply ... [when] a net operating loss".
246(b)(3): "65 percent" for 20-percent-owned corporations, then "50 percent"
for other dividends with income reduced by gross 20-percent-owned dividends.
The existing single-tier company record cannot describe a mixed dividend pool.
This helper prices the stated single tier; affiliated qualifying dividends at
100% and foreign-source exemptions retain their separate treatment. Holding,
debt-financing and issuer qualifications remain the existing input contract.
California is a separate jurisdiction: this federal limit is not applied to its
family. Its existing deduction policy is left for a separate statutory review.
-/
namespace UsGlobal.DividendDeduction
open TaxKernel TaxKernel.Global
/-- 26 U.S.C. § 164(a)(3) ("State and local ... income ... taxes" paid or accrued) and § 246(b)(1):
deduct modeled California franchise tax only when the corporation has a stated California region (`Corporate.inCalifornia`). -/
def stateTax (co : Company) (stateExemption : Int) : Int :=
  if Corporate.inCalifornia co then
    let ca : Company := { co with exemptIncome := co.exemptIncome + stateExemption, dividendsReceived := 0 }
    (Corporate.caRegime ca).citTax ca
  else 0

#guard stateTax { profit := 70000 } 65000 == 0
#guard stateTax { profit := 70000, region := "CA" } 65000 == 800

def allowed (dividend rate income : Int) : Int :=
  let full := divR .down (pos dividend * rate) 10000
  if rate == 10000 || income - full < 0 then full
  else min full (divR .down (pos income * rate) 10000)
#guard allowed 100000 6500 70000 == 45500
#guard allowed 100000 6500 60000 == 65000
#guard allowed 100000 6500 65000 == 42250
#guard allowed 100000 5000 70000 == 35000
#guard allowed 100000 5000 40000 == 50000
#guard allowed 100000 10000 70000 == 100000
end UsGlobal.DividendDeduction
