import PlGlobal.Pit
import PlGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Poland: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| company line `entityKind` "fund" (`taxableCategoryIncome`, `fundRulesBefore2017`) | CIT art. 6 ust. 1 pkt 10 and art. 17 ust. 1 pkt 57 (closed-end funds exempt except the listed categories, from 2017); `fundRulesBefore2017` applies the rule in force before 1 January 2017 (whole income exempt) |
| company line `entityKind` "ska" (`skaRulesBefore2014`) | CIT art. 1 ust. 3 (SKA a CIT payer from 1 January 2014); `skaRulesBefore2014` applies the rule before that date (income taxed at the partners, shareholders on distribution) |
| assets[] `structureDepreciationBase` | ustawa o podatkach i opłatach lokalnych art. 4 ust. 1 pkt 3, art. 5 ust. 1 pkt 3 (2 % of the depreciation base of structures) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/PL.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace PlGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the HouseholdLine, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => g.raw.setObjVal! TaxKernel.K.«household».name (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


def ek (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw
def keyed (g : CanonGlobal) : Bool :=
  (g.entity == .company && (ek g == "fund" || ek g == "ska")) || (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).any (has · "structureDepreciationBase")

def coverF : Family :=
  { name := "1200/4100 optional inputs (funds, structures)", covers := [],
    run := fun _ g _ =>
      if !keyed g then [] else
      (if g.entity == .company && ek g == "fund" && !TaxKernel.K.«fundRulesBefore2017».bool (co g) then
        [charge .cit "Podatek dochodowy od osób prawnych (FIZ: dochody nieobjęte zwolnieniem)" (pos (TaxKernel.K.«taxableCategoryIncome».int (co g) (pos (g.company.profit - pos (TaxKernel.K.«exemptCategoryIncome».int (co g)))))) id (fun b => bp b 1900)
          (statute := "CIT art. 17 ust. 1 pkt 57 (from 2017): income of a closed-end fund from partnerships, interest and other listed categories taxed at 19 %")] else [])
      ++ ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.filter (fun (a, _) => TaxKernel.K.«structureDepreciationBase».has a)).map fun (a, i) =>
        charge .propertyRecurrent "Podatek od nieruchomości (budowle)" (pos (TaxKernel.K.«structureDepreciationBase».int a)) id (fun b => bp b 200) (event := s!"asset {i + 1}") (level := .local)
          (statute := "ustawa o podatkach i opłatach lokalnych art. 4 ust. 1 pkt 3 (base: the value for depreciation), art. 5 ust. 1 pkt 3 (2 %)") }

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p =>
        if g.entity == .company && (ek g == "fund" || (ek g == "ska" && (TaxKernel.K.«skaRulesBefore2014».bool (co g) || lawBeforeD g "2014-01-01")))
        then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else f

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFam ++ [coverF] }

end PlGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : PlGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : PlGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : PlGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
