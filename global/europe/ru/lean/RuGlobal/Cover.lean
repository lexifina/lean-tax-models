import RuGlobal.Pit
import RuGlobal.NonResident
import RuGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import RuGlobal.ChargeIds

/-!
# Russia: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| adult `cfcProfit`, `cfcFixedProfit` | NK RF art. 25.15 (profit of a controlled foreign company), art. 224 p. 1.1 (13 % to RUB 5 million, 15 % above), art. 227.2 (fixed profit: RUB 5,000,000 of tax a year) |
| company `itAccreditation` {itRevenueShareBp} | NK RF art. 284 p. 1.15 (accredited IT companies with at least 70 % of income from IT activities: 5 % from 2025) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/RU.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace RuGlobal.Cover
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


def keyed (g : CanonGlobal) : Bool := (adultsOf g).any (has · "cfcProfit") || (g.entity == .company && TaxKernel.K.«itAccreditation».has (co g))
def itEligible (g : CanonGlobal) : Bool := g.entity == .company && TaxKernel.K.«itAccreditation».has (co g) && intField ((co g).getObjValD TaxKernel.K.«itAccreditation».name) "itRevenueShareBp" 0 ≥ 7000

def coverF : Family :=
  { name := "1100/1200 optional inputs (CFC profit, IT companies)", covers := [],
    run := fun _ g _ =>
      if !keyed g then [] else
      if g.entity == .company then
        if itEligible g then [charge .cit "Налог на прибыль организаций (IT, 5 %)" (pos g.company.profit) id (fun b => bp b 500)
          (statute := "NK RF art. 284 p. 1.15 (accredited IT company, IT income at least 70 %): 5 % from 2025")] else []
      else
        (adultsOf g).zipIdx.filterMap fun (a, i) =>
          if !TaxKernel.K.«cfcProfit».has a then none else
          let x := pos (TaxKernel.K.«cfcProfit».int a)
          some (flatCharge .pit "НДФЛ: прибыль контролируемой иностранной компании" (chargeId := some RuGlobal.ChargeIds.tax)
            (if TaxKernel.K.«cfcFixedProfit».bool a then 5000000 else bp (min x 5000000) 1300 + bp (pos (x - 5000000)) 1500) (event := s!"adult {i + 1}")
            (statute := "NK RF art. 25.15, art. 224 p. 1.1 (13 % / 15 %); art. 227.2: an individual who elects the fixed profit pays RUB 5,000,000 whatever the CFC profit")) }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then { f with run := fun a g p => if itEligible g then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else f

/-- gfr1 (2026-11-30): also the PIT of a household of non-resident adults (НК РФ ст. 224 п. 3; `NonResident.lean`). -/
def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [coverF], pit := RuGlobal.NonResident.wrapPit m.pit }

end RuGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : RuGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : RuGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : RuGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
