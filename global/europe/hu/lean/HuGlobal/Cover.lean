import HuGlobal.Pit
import HuGlobal.Corporate

/-!
# Hungary: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `kataRevenue`, `kataBusinessClients`, `kataRulesBefore2022` | Kata tv. (2022. évi XIII. tv.) §§ 2-3 (only sole traders selling to private individuals), § 7 (1), (4)-(5) (HUF 50,000 a month, 40 % on revenue above HUF 18 million); `kataRulesBefore2022` applies the rule in force before 1 September 2022 (2012. évi CXLVII. tv.: business clients allowed, 40 % tax on the payer above HUF 3 million a year from one taxpayer, § 8 (6)) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/HU.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace HuGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the Canon, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD "adults" with
    | .arr xs => j.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? "household" with
    | .ok h => g.raw.setObjVal! "household" (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


def keyed (g : CanonGlobal) : Bool := (adultsOf g).any (has · "kataRevenue")

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-- Tbj. § 4 points 11,17 and Tny. § 18 (1) g): the annual retired flag with pension after age 65 asserts supplemental status unless huPensioner is explicit. -/
def supplementalDeclared (a : Json) : Bool :=
  boolField a "huPensioner" (boolField a "retired" && intField a "age" 0 ≥ 65 && intField a "pension" 0 > 0)
/-- Kata tv. §§ 2 point 2(b), 3, 5(1)(h): asserted supplemental status excludes post-2022 KATA; ordinary income facts remain necessary. -/
def kataSupplementalUnsupported (g : CanonGlobal) : List String :=
  if (adultsOf g).any (fun a => supplementalDeclared a &&
      !(boolField a "kataRulesBefore2022" || lawBeforeD g "2022-09-01") &&
      (strField a "huRegime" "" == "kata" || has a "kataRevenue")) then
    ["KATA unavailable for explicitly asserted supplemental activity; ordinary business taxation needs separate income facts"]
  else []
/-- Kata tv. § 2 point 2(a), § 3: a declared full year of 36-hour employment excludes post-2022 KATA. -/
def kataFullTimeUnsupported (g : CanonGlobal) : List String :=
  if (adultsOf g).any (fun a => intField a "huFullTimeMonths" (-1) ≥ 12 &&
      !(boolField a "kataRulesBefore2022" || lawBeforeD g "2022-09-01") &&
      (strField a "huRegime" "" == "kata" || has a "kataRevenue")) then
    ["KATA unavailable for asserted all-year employment of at least 36 hours per week; ordinary business taxation needs separate income facts"]
  else []
/-- Kata tv. § 5 (1) g): a company-paid non-taxi receipt ends KATA;
ordinary replacement liabilities need booked income and payment timing. -/
def kataCompanyUnsupported (g : CanonGlobal) : List String :=
  if (adultsOf g).any (fun a => (has a "kataRevenue" || strField a "huRegime" "" == "kata") &&
      strField a "huRegime" "" != "ordinary" && boolField a "kataBusinessClients" &&
      !(boolField a "huKataTaxi493211") &&
      !(boolField a "kataRulesBefore2022" || lawBeforeD g "2022-09-01")) then
    ["KATA ended before an asserted non-taxi company-payer receipt; ordinary business income, contributions and earlier KATA months need separate facts"]
  else []

def coverF (m : GlobalModel) : Family :=
  { name := "1100 itemised tax of small taxpayers (optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      (adultsOf g).zipIdx.filterMap fun (a, i) =>
        -- Kata tv. § 7 (1), (4)-(5): the household regime already charges this person's fixed and excess tax.
        if !has a "kataRevenue" || strField a "huRegime" "" == "kata" then none else
        let r := pos (intField a "kataRevenue")
        let old := boolField a "kataRulesBefore2022" || lawBeforeD g "2022-09-01"
        -- Kata tv. §§ 2 point 2(b), 3, 5(1)(h): no fixed charge for asserted Tbj supplemental activity.
        if supplementalDeclared a && !old then none
        -- Kata tv. § 2 point 2(a), § 3: full-year 36-hour employment excludes the fixed assessment.
        else if intField a "huFullTimeMonths" (-1) ≥ 12 && !old then none
        -- Kata tv. § 5 (1) g): non-taxi company receipts end eligibility before payment;
        -- gross receipts do not establish the ordinary withdrawal or its active months.
        else if boolField a "kataBusinessClients" && !old && !(boolField a "huKataTaxi493211") then none
        else
          let payer := if old && boolField a "kataBusinessClients" then bp (pos (r - 3000000)) 4000 else 0
          some (flatCharge .pit "Kisadózó vállalkozások tételes adója" (600000 + bp (pos (r - 18000000)) 4000 + payer) (event := s!"adult {i + 1}")
            (statute := "Kata tv. (2022. évi XIII. tv.) § 7 (1) HUF 50,000 a month, (4)-(5) 40 % above HUF 18 million" ++ (if old then "; before 1.9.2022 (2012. évi CXLVII. tv. § 8 (6)): 40 % on the payer above HUF 3 million a year" else ""))) }

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [coverF m] }

end HuGlobal.Cover
