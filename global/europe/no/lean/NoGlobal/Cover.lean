import NoGlobal.Pit
import NoGlobal.Corporate
import NoGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Norway: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (assets[]) | Provision |
|---|---|
| `marketValue`, `primaryResidence` | skatteloven §§ 4-10 (primary home 25 % of market value up to NOK 10 million and 70 % above; other homes 100 %), 4-12 (shares and business assets 80 %; Stortingets skattevedtak 2025), 4-1 (other property at market value) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/NO.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace NoGlobal.Cover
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


def keyed (g : CanonGlobal) : Bool := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).any (has · "marketValue")

/-- Formuesverdi of an asset at market value `v`. -/
def formuesverdi (k : AssetKind) (j : Json) (v : Int) : Int :=
  if k == .home && TaxKernel.K.«primaryResidence».bool j true then bp (min v 10000000) 2500 + bp (pos (v - 10000000)) 7000
  else if k == .listedShares || k == .unlistedShares || k == .business then bp v 8000
  else v

/-- Skatteloven §4-19(2)-(3): common asset/debt pool for a single person or jointly assessed spouses.
The supported allocation here is primary/secondary dwellings, listed shares and bank deposits.
Unlisted-company underlying values, business categories and foreign-property allocation remain outside this path. -/
def debtPoolSupported (g : CanonGlobal) : Bool :=
  (g.household.adults.length ≤ 1 || g.household.married) &&
  g.assets.all (fun a => a.kind == .home || a.kind == .listedShares || a.kind == .deposits)

def forAssets (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  if js.length != g.assets.length then g else
  let assets := (g.assets.zip js).map fun (a, j) =>
    if TaxKernel.K.«marketValue».has j then let v := pos (TaxKernel.K.«marketValue».int j); { a with value := v, assessed := formuesverdi a.kind j v } else a
  let debt := isum (assets.map (fun a => pos a.debt))
  let total := isum (assets.map (fun a => pos a.value))
  let shares := isum ((assets.zip js).map fun (a, j) =>
    if a.kind == .listedShares && TaxKernel.K.«marketValue».has j then pos a.value else 0)
  let reduction := if debtPoolSupported g && total > 0 then debt * shares * 2000 / (total * 10000) else 0
  -- WealthTax consumes the aggregate debt only. Store the adjusted pool once, without per-record rounding.
  { g with assets := if reduction == 0 then assets else
      assets.zipIdx.map (fun (a, i) => { a with debt := if i == 0 then pos (debt - reduction) else 0 }) }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .wealth then { f with run := fun a g p => if keyed g then f.run a (forAssets g) p else f.run a g p } else f

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam,
           route := fun g => Capital.routeBondDisposals g (m.route g),
           unsupported := fun a g => m.unsupported a g ++ (if keyed g then ["formuesverdi from marketValue: primary home 25 % to NOK 10 million and 70 % above; listed shares 80 %. Section 4-19 debt allocation is implemented for domestic dwellings, listed shares and deposits in a single-person or joint-spouse pool. Grade C for other categories: unlisted-company underlying values, business asset classification, foreign property and separate-owner allocation require further facts."] else []) }

end NoGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : NoGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : NoGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : NoGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
