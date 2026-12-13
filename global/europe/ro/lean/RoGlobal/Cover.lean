import RoGlobal.Pit
import RoGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Romania: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (company) | Provision |
|---|---|
| `microEnterprise` {employees, specificActivity, eurRate} | Codul fiscal arts. 47-52 (micro-enterprise tax on revenue: revenue up to EUR 250,000 in 2025 and EUR 100,000 from 2026, at least one employee; 1 % where revenue is at most EUR 60,000 and the activity is not one of art. 51 (1^1), else 3 % in 2025; a single 1 % rate in 2026, OUG 89/2025 I(4), II(1)) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/RO.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace RoGlobal.Cover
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


def eligible (y : Nat) (g : CanonGlobal) : Bool :=
  let mi := (co g).getObjValD TaxKernel.K.«microEnterprise».name
  let eur := TaxKernel.K.«eurRate».int mi 49741
  g.entity == .company && TaxKernel.K.«microEnterprise».has (co g) && TaxKernel.K.«employees».int mi 1 ≥ 1
  && g.company.turnover * 10000 ≤ (if y ≥ 2026 then 100000 else 250000) * eur

def rate (g : CanonGlobal) : Int :=
  let mi := (co g).getObjValD TaxKernel.K.«microEnterprise».name
  if g.company.turnover * 10000 ≤ 60000 * TaxKernel.K.«eurRate».int mi 49741 && !TaxKernel.K.«specificActivity».bool mi then 100 else 300

/-- OUG 89/2025 art. I(4), Fiscal Code art. 51(1): "Cota de impozit pe veniturile
microîntreprinderilor este de 1%." Art. II(1): "intră în vigoare la data de 1 ianuarie 2026".
Official ANAF PDF dated 23 December 2025: static.anaf.ro/static/10/Anaf/legislatie/OUG_89_2025.pdf;
SHA256 135051fde8008bcddc8982586827fbfaddc49a57c1fa50b25d8dc4521e7ba728.
The opt-in microEnterprise input supplies established eligibility under art. 47-48;
this corrects its rate, not the existing eligibility or tax-base approximations.
2025 retains art. 51(1)'s 1%/3% classification. -/
def rateForYear (y : Nat) (g : CanonGlobal) : Int :=
  if y == 2026 then 100 else rate g

def microF (y : Nat) : Family :=
  { name := "1200 micro-enterprise tax (optional input)", covers := [],
    run := fun _ g _ => if !eligible y g then [] else
      [charge .cit "Impozit pe veniturile microîntreprinderilor" (pos g.company.turnover) id (fun b => bp b (rateForYear y g))
        (statute := if y == 2026 then "Codul fiscal art. 47 (micro-enterprise eligibility), art. 51(1): 1% from 1 January 2026 (OUG 89/2025 I(4), II(1)); art. 53 (taxable revenue)" else "Codul fiscal art. 47 (revenue up to EUR 250,000 in 2025, EUR 100,000 from 2026; at least one employee), art. 51 (1 % / 3 %), art. 53 (base: revenue)")] }

def wrapFam (y : Nat) (f : Family) : Family :=
  if f.covers.contains .cit then { f with run := fun a g p => if eligible y g then (f.run a g p).filter (fun ch => ch.oecd != .cit || ch.bearer == .withheld) else f.run a g p }
  else f

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapFam y) ++ [microF y],
           unsupported := fun a g => m.unsupported a g ++ (if TaxKernel.K.«microEnterprise».has (co g) && g.entity == .company then ["micro-enterprise: the EUR thresholds converted at eurRate (default 4.9741, BNR rate at the end of 2024); the shareholder tests of art. 47 not checked"] else []) }

end RoGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : RoGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : RoGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : RoGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
