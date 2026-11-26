import NzGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# New Zealand: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

Income Tax Act 2007:
* **Trusts** (`"entityKind": "trust"` on a company line; no company tax): trustee income (net income less beneficiary
  income, `beneficiaryIncome`) at 39 % (Sch 1 Part A cl. 4, from 1 April 2024; 33 % before, `lawDate`); s. HC 26:
  foreign-sourced amounts of a trust whose settlors are not resident (`settlorNonResident`, `foreignSourcedIncome`) are
  exempt.
* **Fringe benefit tax** on vouchers given to employees (adult `vouchers`, `vouchersPooled`): s. CX 2; unclassified
  benefits up to 300 a quarter (1,200 a year) exempt (s. RD 45); rate 63.93 % (single rate) or 49.25 % (pooled,
  Sch 1 Part C).
* **Portfolio investment entities** (`incomes[]` kind `pieIncome`, `pirBp`): the investor's attributed income is taxed
  at the prescribed investor rate (ss. HM 2, HM 55; s. YA 1: 10.5 % with taxable income to 15,600 and total to 53,500;
  17.5 % to 53,500 and 78,100; else 28 %) and is excluded from taxable income.
* **Employee share schemes** (`incomes[]` kind `employeeShares`: `valueAtTaxingDate`, `valueAtAcquisition`, `paid`):
  the benefit is employment income at the share scheme taxing date (s. CE 2, s. CE 7B, from 12 May 2017; `lawDate`
  before: at acquisition).
* **Donations** (`incomes[]` kind `donation`, `person`, `benefitToDonor`): tax credit of one third (s. LD 1, refundable:
  s. LA 7) of each person's gifts up to that person's taxable income (Tax Administration Act 1994 s. 41A (3), (4)); a
  payment for which the payer gets a benefit (fees) is not a gift (s. LD 3).
* **GST registration below the threshold** (company flag `gstRegistered`, turnover under 60,000: GST Act 1985 s. 51 (3)):
  output tax 15 % on sales less input tax on purchases (ss. 8, 20); a negative result is a refund.
-/

namespace NzGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : String) : Bool := g.company.flags.contains k
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }
def wageCharge (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))
def ek (g : CanonGlobal) : String := strField g.raw "entityKind" ""
def keyed (g : CanonGlobal) : Bool := ek g == "trust"
def adjust (g : CanonGlobal) : CanonGlobal := setProfit g 0
def pir (a : Json) (j : Json) : Int :=
  if has j "pirBp" then intField j "pirBp" else
  let ti := intField a "wages" + intField a "selfEmployment"
  let tot := ti + intField j "amount"
  if ti ≤ 15600 && tot ≤ 53500 then 1050 else if ti ≤ 53500 && tot ≤ 78100 then 1750 else 2800
def fbt (a : Json) : Int :=
  let v := pos (intField a "vouchers")
  if v ≤ 1200 then 0 else mulBp v (if boolField a "vouchersPooled" then 4925 else 6393)
def essBenefit (g : CanonGlobal) (j : Json) : Int :=
  pos ((if lawDate g < "2017-05-12" then intField j "valueAtAcquisition" else intField j "valueAtTaxingDate") - intField j "paid")
def trustCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || ek g != "trust" then [] else
  let foreignEx := if cb g "settlorNonResident" then pos (ci g "foreignSourcedIncome") else 0
  let t := pos (g.company.profit - pos (ci g "beneficiaryIncome") - foreignEx)
  [flatCharge .pit "Trustee income tax" (mulBp t (if lawDate g < "2024-04-01" then 3300 else 3900)) (base := t)
    (statute := "Income Tax Act 2007 s. HC 24, s. HC 26, Sch 1 Part A cl. 4 (39 % from 1 April 2024)")]
/-- a money amount of the 1.x model's JSON detail (currency units with cents) in cents -/
def centsField (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => (n.mantissa * 100) / ((10 : Int) ^ n.exponent)
  | _ => 0
/-- gifts (`incomes[]` kind `donation`) made by adult `i` (`person`, 0 when absent); a payment for which the payer gets a
benefit is not a gift (s. LD 3) -/
def giftsOf (g : CanonGlobal) (i : Nat) : Int :=
  sumI ((incomesOf g "donation").filter (fun j => natField j "person" == i))
    (fun j => if boolField j "benefitToDonor" then 0 else pos (intField j "amount"))
/-- Donation tax credit: one third of the gifts (s. LD 1), a refundable credit (s. LA 7). The gifts a person makes in a
tax year count only up to that person's taxable income (Tax Administration Act 1994 s. 41A (3), (4): the Commissioner
reduces the total to it), after the gifts the 1.x model already credits from `charitable` (its `persons[i]`
`donationCredit`, one third of the gifts it allowed). A gift by a person the line does not have counts nothing. -/
def donationCredits (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let all := sumI (incomesOf g "donation") (fun j => if boolField j "benefitToDonor" then 0 else pos (intField j "amount"))
  if all == 0 then [] else
  let ps := (arrField ((pit args g.household).getObjValD "detail") "persons").toList
  let d := isum (ps.zipIdx.map (fun (p, i) =>
    min (giftsOf g i) (pos (centsField p "taxableIncome" - 3 * centsField p "donationCredit") / 100)))
  [flatCharge .pit "Donation tax credit" (-(d / 3))
    (statute := "Income Tax Act 2007 s. LD 1, s. LD 3, s. LA 7 (refundable); Tax Administration Act 1994 s. 41A (3), (4) (gifts up to the person's taxable income)")]
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  trustCharges g ++ (if g.companyOnly then [] else
    ((adultsJ g).zipIdx.filter (fun (a, _) => has a "vouchers")).map (fun (a, i) =>
      flatCharge .pit s!"Fringe benefit tax (employee {i + 1})" (fbt a) (bearer := .employer)
        (statute := "Income Tax Act 2007 s. CX 2, s. RD 45 (300 a quarter), Sch 1 Part C (63.93 %; 49.25 % pooled)"))
    ++ (incomesOf g "pieIncome").map (fun j =>
      let a := (adultsJ g).getD (natField j "person") Json.null
      flatCharge .pit "PIE income at the prescribed investor rate" (mulBp (pos (intField j "amount")) (pir a j)) (base := intField j "amount")
        (statute := "Income Tax Act 2007 s. HM 2, s. HM 55, s. YA 1 (PIR 10.5 / 17.5 / 28 %)"))
    ++ wageCharge pit args g ((incomesOf g "employeeShares").map fun j => (natField j "person", essBenefit g j))
         "Income tax: employee share scheme benefit" "Income Tax Act 2007 s. CE 2, s. CE 7B (taxing date, from 12 May 2017); rates: 1.x model"
    ++ donationCredits pit args g)
  ++ (if g.entity == .company && flag g "gstRegistered" && g.company.turnover < 60000 then
       [flatCharge .vat "GST of a person registered below the threshold" (mulBp (isum (g.company.sales.map (·.net)) - isum (g.company.inputs.map (·.net))) 1500)
         (statute := "Goods and Services Tax Act 1985 s. 8 (15 %), s. 20 (input tax), s. 51 (3) (registration below 60,000)")] else [])

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (NZ)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { NzGlobal.dated with base := withCover NzGlobal.dated.base, years := NzGlobal.dated.years.map withCover }

#guard fbt (Json.mkObj [("vouchers", (1200 : Nat))]) == 0

end NzGlobal.Cover
