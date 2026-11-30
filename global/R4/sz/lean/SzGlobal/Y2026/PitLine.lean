import SzTax.Legacy
import TaxKernel.Global
import SzGlobal.Y2026.Pit.Basic

/-! # Eswatini 2026: the PIT line (pit)

The 1.x model (`SzTax`) is the year of assessment 2025/26 (1 July 2025 - 30 June 2026), the model's key 2025; key 2026 is
the year 2026/27. Its amounts are year-less constants, so the copy (namespace `SzTax26`, by
) is a 2026-only module patched; `copyLine` sends 2026 lines to it
and every other year to the 1.x line (`origLine`).

2026/27 changes (pit): ENPF (Statutory Contributions) Regulations 2025 (Legal Notice No. 5 of 2025) reg. 2
(1) (b)-(c), as reproduced by the Fund: the employee's 5 % on wages up to E4,300 a month in calendar 2026 and E4,600 in
2027, so July-December 2026 at E4,300 and January-June 2027 at E4,600 (2025/26: E4,000 then E4,300). Rates (20-33 %),
the rebate (E8,200; E10,900 over 60) and the 10 % on dividends and interest: unchanged (PwC Eswatini, last reviewed
17.11.2026). -/

namespace SzGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SzTax.country.computeWith args c).toJson

/-- Non-resident individual (in force throughout 2026/27). Income Tax Order 1975 Third Schedule Part I para 2, as
replaced by Act 20 of 2023 s. 39 (the 2013 text, para 1 (c), is the same rule): "In the case of a person (other than a
company or trust) who, during the year of assessment was not resident in Eswatini, the rate of tax to be levied shall
not reduce the total tax payable below an amount equal — (a) to 10 per cent (10%) for each Lilangeni of taxable
income". An adult with `resident = false` pays at least 10 % of taxable income (the rebate cannot take the tax lower);
an adult with a pension (3 % on that part) is left as computed and flagged. -/
def nrFloorExtra (c : Canon) : Int :=
  let js := arrField c.raw "adults"
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let w5 := (c.bool? "w5Contrib").getD true
  let annualCap := (c.bool? "szEnpfAnnualCap").getD false
  let fund (a : Adult) : Int :=
    if w5 then (if annualCap then SzTax26.enpf.amount a.wages else SzTax26.enpfMonthly a.wages) else 0
  let nr (i : Nat) : Bool := match js[i]? with
    | some j => (match j.getObjVal? "resident" with | .ok (.bool false) => true | _ => false)
    | none => false
  sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    if !(nr i) || a.pension != 0 then 0 else
    let ti := pos (a.wages - fund a + a.selfEmployment + a.pension + share c.rentalIncome i)
    pos (divR .down (1000 * ti) BP - SzTax26.personTax a.age ti))

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let o := SzTax26.country.computeWith args c
    let x := nrFloorExtra c
    let u := o.unsupported ++ ["non-resident individual: tax not below 10 % of taxable income (Third Schedule Part I para 2); non-resident dividend and interest rates not separated"]
    (if x == 0 then o else { o with incomeTax := o.incomeTax + x, unsupported := u }).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (PATTERN.md, at2026 form). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end SzGlobal.Y2026
