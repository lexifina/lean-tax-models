import EsGlobal.Pit
import EsGlobal.Corporate

/-!
# Spain: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| adult `impatriateRegime`, `yearsSinceArrival` | LIRPF art. 93 (Ley 28/2022): 24 % on employment income up to EUR 600,000 and 47 % above, for the year of arrival and the five following |
| disposals[] `fundTransfer`, `fundParticipants` | LIRPF art. 94.1 a) (transfer between collective investment institutions with at least 500 participants: no gain) |
| company line `entityKind` "fund" (`shareholders`) / "reit" (`undistributedProfit`) | LIS art. 29.4 a) (1 % for SICAVs and funds with at least 100 shareholders); Ley 11/2009 arts. 8-9 (SOCIMI: 0 %, 15 % on undistributed profits, Ley 11/2021) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/ES.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace EsGlobal.Cover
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


def ek (g : CanonGlobal) : String := strField g.raw "entityKind"
def keyed (g : CanonGlobal) : Bool :=
  (adultsOf g).any (fun a => boolField a "impatriateRegime" || boolField a "inboundRegimeElected") || (arr (g.raw.getObjValD "disposals")).any (fun d => boolField d "fundTransfer")
  || (g.entity == .company && (ek g == "fund" || ek g == "reit"))

/-- concepts `inboundRegimeElected`, `yearsResident` (aliases `impatriateRegime`, `yearsSinceArrival`) and
`yearsNonResidentBefore` (art. 93.1 a: not resident in Spain in the five previous tax periods; absent: taken as met) -/
def impatriate (y : Nat) (a : Json) : Bool := (boolField a "impatriateRegime" || boolField a "inboundRegimeElected")
  && intField a "yearsResident" (intField a "yearsSinceArrival" 0) ≤ 5 && intField a "yearsNonResidentBefore" 5 ≥ 5
def flat (w : Int) : Int := bp (min (pos w) 600000) 2400 + bp (pos (w - 600000)) 4700

def coverF (m : GlobalModel) (y : Nat) : Family :=
  { name := "1100/1200 optional inputs (impatriates, collective investment)", covers := [],
    run := fun args g _ =>
      if !keyed g then [] else
      if g.entity == .company then
        let p := pos g.company.profit
        if ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 then
          [charge .cit "Impuesto sobre Sociedades (instituciones de inversión colectiva, 1 %)" p id (fun b => bp b 100)
            (statute := "LIS art. 29.4 a): 1 % for SICAVs and investment funds with at least 100 shareholders")]
        else if ek g == "reit" then
          [charge .cit "Impuesto sobre Sociedades (SOCIMI)" p (fun _ => pos (intField (co g) "undistributedProfit")) (fun b => bp b 1500)
            (statute := "Ley 11/2009 art. 9.1 (0 %), 9.4 (15 % on profits not distributed, Ley 11/2021)")]
        else []
      else
        (adultsOf g).zipIdx.filterMap fun (a, i) =>
          if !impatriate y a then none else
          let w := (g.household.adults.getD i default).wages
          let without := asIf m args g (setAdult g i "wages" (fun _ => 0))
          some (flatCharge .pit "IRPF régimen especial (trabajadores desplazados)" (flat w + without) (event := s!"adult {i + 1}")
            (statute := "LIRPF art. 93 (Ley 28/2022): employment income taxed as a non-resident, 24 % up to EUR 600,000 and 47 % above, in place of the IRPF on it")) }

def forDisposals (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "disposals")
  if js.length != g.disposals.length then g else
  { g with disposals := ((g.disposals.zip js).filter fun (_, j) => !(boolField j "fundTransfer" && intField j "fundParticipants" 0 ≥ 500)).map (·.1) }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p => if g.entity == .company && (ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 || ek g == "reit")
        then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else { f with run := fun a g p => if keyed g then f.run a (forDisposals g) p else f.run a g p }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [coverF m y] }

end EsGlobal.Cover
