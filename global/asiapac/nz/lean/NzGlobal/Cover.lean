import NzGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : TaxKernel.InputKey) (_h : k.kind ∈ TaxKernel.boolKinds := by decide) : Bool :=
  g.company.flags.contains k.name
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }
def wageCharge (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))
def ek (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw ""
def keyed (g : CanonGlobal) : Bool := ek g == "trust"
def adjust (g : CanonGlobal) : CanonGlobal := setProfit g 0
def pir (a : Json) (j : Json) : Int :=
  if TaxKernel.K.«pirBp».hasEntry j then TaxKernel.K.«pirBp».int j else
  let ti := TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a
  let tot := ti + TaxKernel.K.«amount».int j
  if ti ≤ 15600 && tot ≤ 53500 then 1050 else if ti ≤ 53500 && tot ≤ 78100 then 1750 else 2800
def fbt (a : Json) : Int :=
  let v := pos (TaxKernel.K.«vouchers».int a)
  if v ≤ 1200 then 0 else mulBp v (if TaxKernel.K.«vouchersPooled».bool a then 4925 else 6393)
def essBenefit (g : CanonGlobal) (j : Json) : Int :=
  pos ((if lawDate g < "2017-05-12" then TaxKernel.K.«valueAtAcquisition».int j else TaxKernel.K.«valueAtTaxingDate».int j) - TaxKernel.K.«paid».int j)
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
  sumI ((incomesOf g "donation").filter (fun j => TaxKernel.K.«person».nat j == i))
    (fun j => if TaxKernel.K.«benefitToDonor».bool j then 0 else pos (TaxKernel.K.«amount».int j))
/-- Donation tax credit: one third of the gifts (s. LD 1), a refundable credit (s. LA 7). The gifts a person makes in a
tax year count only up to that person's taxable income (Tax Administration Act 1994 s. 41A (3), (4): the Commissioner
reduces the total to it), after the gifts the 1.x model already credits from `charitable` (its `persons[i]`
`donationCredit`, one third of the gifts it allowed). A gift by a person the line does not have counts nothing. -/
def donationCredits (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let all := sumI (incomesOf g "donation") (fun j => if TaxKernel.K.«benefitToDonor».bool j then 0 else pos (TaxKernel.K.«amount».int j))
  if all == 0 then [] else
  let ps := (arrField ((pit args g.household).getObjValD TaxKernel.K.«detail».name) "persons").toList
  let d := isum (ps.zipIdx.map (fun (p, i) =>
    min (giftsOf g i) (pos (centsField p "taxableIncome" - 3 * centsField p "donationCredit") / 100)))
  [flatCharge .pit "Donation tax credit" (-(d / 3))
    (statute := "Income Tax Act 2007 s. LD 1, s. LD 3, s. LA 7 (refundable); Tax Administration Act 1994 s. 41A (3), (4) (gifts up to the person's taxable income)")]
def extra (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  trustCharges g ++ (if g.companyOnly then [] else
    ((adultsJ g).zipIdx.filter (fun (a, _) => TaxKernel.K.«vouchers».hasEntry a)).map (fun (a, i) =>
      flatCharge .pit s!"Fringe benefit tax (employee {i + 1})" (fbt a) (bearer := .employer)
        (statute := "Income Tax Act 2007 s. CX 2, s. RD 45 (300 a quarter), Sch 1 Part C (63.93 %; 49.25 % pooled)"))
    ++ (incomesOf g "pieIncome").map (fun j =>
      let a := (adultsJ g).getD (TaxKernel.K.«person».nat j) Json.null
      flatCharge .pit "PIE income at the prescribed investor rate" (mulBp (pos (TaxKernel.K.«amount».int j)) (pir a j)) (base := TaxKernel.K.«amount».int j)
        (statute := "Income Tax Act 2007 s. HM 2, s. HM 55, s. YA 1 (PIR 10.5 / 17.5 / 28 %)"))
    ++ wageCharge pit args g ((incomesOf g "employeeShares").map fun j => (TaxKernel.K.«person».nat j, essBenefit g j))
         "Income tax: employee share scheme benefit" "Income Tax Act 2007 s. CE 2, s. CE 7B (taxing date, from 12 May 2017); rates: 1.x model"
    ++ donationCredits pit args g)
  ++ (if g.entity == .company && flag g TaxKernel.K.«gstRegistered» && g.company.turnover < 60000 then
       [flatCharge .vat "GST of a person registered below the threshold" (mulBp (isum (g.company.sales.map (·.net)) - isum (g.company.inputs.map (·.net))) 1500)
         (statute := "Goods and Services Tax Act 1985 s. 8 (15 %), s. 20 (input tax), s. 51 (3) (registration below 60,000)")] else [])

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (NZ)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { NzGlobal.dated with base := withCover NzGlobal.dated.base, years := NzGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fbt (Json.mkObj [("vouchers", (1200 : Nat))]) == 0

/- O6C probe pins (expected values by hand from the statute).
PIR (ITA 2007 s YA 1 "prescribed rate", rows 4 and 6): wages 15,600 + PIE 37,900 = 53,500 -> 0.105 (1050 bp); wages 15,601
-> 0.175; wages 15,600 + PIE 37,901 = 53,501 -> 0.175; wages 53,500 + PIE 24,600 = 78,100 -> 0.175; PIE 24,601 -> 0.28; wages
53,501 -> 0.28.
FBT (Sch 1 Part C table 1 rows 4 and 5; s RD 45(3)(a) "more than $1,200"): 1,201 x 0.6393 = 767.80 -> 768; 1,201 x 0.4925 =
591.49 -> 591; 23,457 x 0.6393 = 14,996.06 -> 14996; 23,457 x 0.4925 = 11,552.57 -> 11553.
Trustee (Sch 1 Part A cl 3 "0.39", amended 1 April 2024; 0.33 before): 1,234,567 x 0.39 = 481,481.13 -> 481481;
1,234,567 x 0.33 = 407,407.11 -> 407407.
GST (GST Act 1985 s 8(1) "at the rate of 15%", s 51(1)(a) "$60,000"): (54,321 - 12,345) x 0.15 = 6,296.4 -> 6296; turnover
60,000 is not below the threshold -> no charge from this rule. -/
-- provenance: statute (law/nz_ita2007_sch_wb20260719.txt sha256 d8d88dccfe9e39c8..., ITA 2007 as at 10 July 2026, s YA 1 prescribed rate rows 4 and 6: "$15,600 or less in taxable income", "$53,500 or less", "$78,100 or less", rates 0.105 / 0.175)
#guard [pir (Json.mkObj [("wages", (15600 : Int))]) (Json.mkObj [("amount", (37900 : Int))]),
        pir (Json.mkObj [("wages", (15601 : Int))]) (Json.mkObj [("amount", (0 : Int))]),
        pir (Json.mkObj [("wages", (15600 : Int))]) (Json.mkObj [("amount", (37901 : Int))]),
        pir (Json.mkObj [("wages", (53500 : Int))]) (Json.mkObj [("amount", (24600 : Int))]),
        pir (Json.mkObj [("wages", (53500 : Int))]) (Json.mkObj [("amount", (24601 : Int))]),
        pir (Json.mkObj [("wages", (53501 : Int))]) (Json.mkObj [("amount", (0 : Int))])] == [1050, 1750, 1750, 1750, 2800, 2800]
-- provenance: statute (law/nz_ita2007_sch_wb20260719.txt, Sch 1 Part C table 1 rows 4 and 5 "0.4925", "0.6393" (replaced 1 April 2025); law/ita2007_rd45_mirror.md sha256 e2d31a82..., s RD 45(3)(a) "is more than $1,200")
#guard [fbt (Json.mkObj [("vouchers", (1201 : Int))]), fbt (Json.mkObj [("vouchers", (1201 : Int)), ("vouchersPooled", true)]),
        fbt (Json.mkObj [("vouchers", (23457 : Int))]), fbt (Json.mkObj [("vouchers", (23457 : Int)), ("vouchersPooled", true)])] == [768, 591, 14996, 11553]
-- provenance: statute (law/nz_ita2007_sch_wb20260719.txt, Sch 1 Part A cl 3: "the basic rate of income tax for the trustee on each dollar of the trustee's taxable income is 0.39", amended 1 April 2024)
def o6cTrust (d : String) : CanonGlobal :=
  { id := "t", household := default, entity := .company, year := 2026, company := { profit := 1234567 },
    raw := Json.mkObj [("entityKind", "trust"), ("lawAsOf", d)] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((trustCharges (o6cTrust "2026-06-30")).map (·.due), (trustCharges (o6cTrust "2023-06-30")).map (·.due)) == ([481481], [407407])
-- provenance: statute (law/gst1985_s008_mirror.md sha256 9ae33dfb..., s 8(1) "at the rate of 15%"; law/gst1985_s051_mirror.md sha256 652f5b85..., s 51(1)(a) "has exceeded $60,000")
def o6cGst (t : Int) : CanonGlobal :=
  { id := "c", household := default, entity := .company, year := 2026,
    company := { turnover := t, flags := ["gstRegistered"], sales := [{ good := .food, net := 54321 }], inputs := [{ good := .food, net := 12345 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (((extra (fun _ _ => Json.null) [] (o6cGst 54321)).filter (·.oecd == .vat)).map (·.due),
        ((extra (fun _ _ => Json.null) [] (o6cGst 60000)).filter (·.oecd == .vat)).map (·.due)) == ([6296], [])

end NzGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : NzGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : NzGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : NzGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : NzGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : NzGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
