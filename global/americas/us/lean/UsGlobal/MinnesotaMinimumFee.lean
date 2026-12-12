import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Minnesota minimum fee on corporations, S corporations and partnerships, tax year 2026 (Minn. Stat. § 290.0922)


Official text read:
- Minn. Stat. § 290.0922 (revisor.mn.gov/statutes/cite/290.0922, sha256 5f037e556f465418): subd. 1 (a) "In addition to
  the tax imposed by this chapter ... the franchise tax imposed on a corporation ... other than a corporation treated as
  an "S" corporation ... includes a tax equal to the following amounts: If the sum of the corporation's Minnesota
  property, payrolls, and sales or receipts is: ..." (2019 table); (b) the same table "on a corporation ... treated as
  an S corporation ... and on a partnership ..., other than a partnership that derives over 80 percent of its income
  from farming"; (c) amounts adjusted each year under § 270C.22 from taxable year 2019; subd. 2 exempt entities
  (corporations exempt under § 290.05, REITs, RICs, REMICs, township mutual insurance companies, certain senior housing
  cooperatives).
- Minnesota Department of Revenue, Tax Year 2026 Inflation-Adjusted Amounts (revenue.state.mn.us, inflation-adjusted-
  amounts-2026.pdf, read 4 Dec 2026 in the laptop browser): "290.0922, Subd. 1 Corporate Minimum Fee 2nd Bracket
  Threshold ... $1,280,000 3rd Bracket Threshold ... $2,560,000 4th Bracket Threshold ... $12,830,000 5th Bracket
  Threshold ... $25,640,000 6th Bracket Threshold ... $51,280,000 2nd Bracket Fee ... $260 3rd Bracket Fee ... $770 4th
  Bracket Fee ... $2,560 5th Bracket Fee ... $5,140 6th Bracket Fee ... $12,830".

Inputs (company, `usState` "MN", 2026): `mnPropertyPayrollSales` (the sum), or `mnProperty` + `mnPayroll` +
`mnSales`; `farmingIncomeOver80Pct` (a partnership with more than 80 % farming income is exempt); `mnMinimumFeeExempt`
(an entity of subd. 2). The fee is one line (for a C corporation it is part of the franchise tax, in addition to the
tax on income).
-/
namespace UsGlobal.MinnesotaMinimumFee
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- § 290.0922 subd. 1, 2026 brackets (DOR inflation-adjusted amounts). -/
def fee (pps : Int) : Int :=
  if pps < 1280000 then 0 else if pps < 2560000 then 260 else if pps < 12830000 then 770
  else if pps < 25640000 then 2560 else if pps < 51280000 then 5140 else 12830

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fee 2000000 == 260
#guard fee 1279999 == 0
#guard fee 60000000 == 12830
#guard fee 12830000 == 2560

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "MN" then [] else
  if !(TaxKernel.K.«mnPropertyPayrollSales».has c || TaxKernel.K.«mnProperty».has c || TaxKernel.K.«mnPayroll».has c || TaxKernel.K.«mnSales».has c) then [] else
  if TaxKernel.K.«mnMinimumFeeExempt».bool c false || TaxKernel.K.«farmingIncomeOver80Pct».bool c false then [] else
  let pps := if TaxKernel.K.«mnPropertyPayrollSales».has c then pos (TaxKernel.K.«mnPropertyPayrollSales».int c)
    else pos (TaxKernel.K.«mnProperty».int c) + pos (TaxKernel.K.«mnPayroll».int c) + pos (TaxKernel.K.«mnSales».int c)
  let f := fee pps
  if f == 0 then [] else
  [flatCharge .cit "Minnesota minimum fee" f (level := .state) (base := pps)
    (statute := s!"Minn. Stat. § 290.0922 subd. 1 (a)-(c); MN DOR tax year 2026 inflation-adjusted amounts: Minnesota property, payrolls and sales or receipts {pps} -> {f}")]

def family : Family :=
  { name := "1330 Minnesota minimum fee 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MinnesotaMinimumFee
