import EsGlobal.Pit
import EsGlobal.Corporate

/-!
# Spain: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| adult election flag plus art93EligibilityConfirmed | LIRPF art. 93 eligibility assertion; special computation limited to one adult whose only taxable income is wages |
| disposals[] fundTransfer plus qualifies_under_art94_1a | LIRPF art. 94.1(a): explicit assertion that all applicable transfer conditions are met |
| company line `entityKind` "fund" (`shareholders`) / "reit" (`undistributedProfit`) | LIS art. 29.4 a) (1 % for SICAVs and funds with at least 100 shareholders); Ley 11/2009 arts. 8-9 (SOCIMI: 0 %, 15 % on undistributed profits, Ley 11/2021) |

A special-rule line is used only when its election and eligibility inputs are explicit. Art. 93 is computed only for one
adult whose only taxable income in the global line is wages; its adjustment changes PIT only, leaving social contributions
as separately computed charges. For art. 94, a transfer alone is insufficient: without a per-disposal qualification
assertion the disposal remains in the ordinary capital-gain computation and is listed as unsupported.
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

/-- Change in income tax only; social contributions remain in their own charges. -/
def pitDelta (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  jsonIncomeTax (m.pit args (m.route g')) - jsonIncomeTax (m.pit args (m.route g))

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


def ek (g : CanonGlobal) : String := strField g.raw "entityKind"
def regimeElected (a : Json) : Bool := boolField a "impatriateRegime" || boolField a "inboundRegimeElected"

def art93Signal (a : Json) : Bool := regimeElected a || boolField a "art93EligibilityConfirmed"

def keyed (g : CanonGlobal) : Bool :=
  (adultsOf g).any art93Signal ||
  (arr (g.raw.getObjValD "disposals")).any (fun d => boolField d "fundTransfer" || boolField d "qualifies_under_art94_1a")
  || (g.entity == .company && (ek g == "fund" || ek g == "reit"))

/-- art93EligibilityConfirmed is a per-adult, per-tax-year assertion of the substantive art. 93 conditions;
election remains a separate input. The family computes only a single-adult wage-only line. -/
def impatriate (a : Json) : Bool := regimeElected a && boolField a "art93EligibilityConfirmed"

def art93WageOnly (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity != .company && g.household.adults.length == 1 &&
  g.incomes.isEmpty && g.disposals.isEmpty &&
  (g.household.adults.getD 0 default).selfEmployment == 0 &&
  (g.household.adults.getD 0 default).pension == 0

def flat (w : Int) : Int := bp (min (pos w) 600000) 2400 + bp (pos (w - 600000)) 4700

def coverF (m : GlobalModel) (y : Nat) : Family :=
  { name := "1100/1200 optional inputs (impatriates, collective investment)", covers := [],
    run := fun args g _ =>
      if y != 2025 || g.year != y || !keyed g then [] else
      if g.entity == .company then
        let p := pos g.company.profit
        if ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 then
          [charge .cit "Impuesto sobre Sociedades (instituciones de inversión colectiva, 1 %)" p id (fun b => bp b 100)
            (statute := "LIS art. 29.4 a): 1 % for SICAVs and investment funds with at least 100 shareholders")]
        else if ek g == "reit" then
          [charge .cit "Impuesto sobre Sociedades (SOCIMI)" p (fun _ => pos (intField (co g) "undistributedProfit")) (fun b => bp b 1500)
            (statute := "Ley 11/2009 art. 9.1 (0 %), 9.4 (15 % on profits not distributed, Ley 11/2021)")]
        else []
      else if !art93WageOnly g then [] else
        (adultsOf g).zipIdx.filterMap fun (a, i) =>
          if !impatriate a then none else
          let w := (g.household.adults.getD i default).wages
          let noWage := setAdult g i "wages" (fun _ => 0)
          some (flatCharge .pit "IRPF régimen especial (trabajadores desplazados)"
            (flat w + pitDelta m args g noWage) (event := s!"adult {i + 1}")
            (statute := "LIRPF art. 93.2.e).1.º: ‘Hasta 600.000 euros: 24’; ‘Desde 600.000,01 euros en adelante: 47’; single-adult wage-only scope; art. 93 eligibility confirmed by input")) }

def forDisposals (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "disposals")
  if js.length != g.disposals.length then g else
  { g with disposals := ((g.disposals.zip js).filter fun (_, j) =>
      !(boolField j "fundTransfer" && boolField j "qualifies_under_art94_1a")).map (·.1) }

def art94Signal (d : Json) : Bool := boolField d "fundTransfer" || boolField d "qualifies_under_art94_1a"

def art94Qualified (d : Json) : Bool := boolField d "fundTransfer" && boolField d "qualifies_under_art94_1a"

def unsupported (y : Nat) (_args : List String) (g : CanonGlobal) : List String :=
  let adults := adultsOf g
  if g.year == 2026 && adults.any art93Signal then
      ["1100 IRPF régimen especial (trabajadores desplazados): 2026 not modelled (incomplete)"]
  else if y != 2025 || g.year != y then [] else
  let art93Requested := adults.any art93Signal
  let art93Applied := art93WageOnly g && adults.length == 1 && adults.all impatriate
  let art94Unconfirmed := (arr (g.raw.getObjValD "disposals")).any
    (fun d => art94Signal d && !art94Qualified d)
  (if art93Requested && !art93Applied then
      ["LIRPF art. 93 special-regime eligibility or wage-only income scope is incomplete; the ordinary PIT output remains in use"] else []) ++
  (if art94Unconfirmed then
      ["LIRPF art. 94 reinvestment eligibility is not confirmed; the disposal remains in ordinary capital-gain computation"] else [])

def wrapFam (y : Nat) (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p => if g.year == y && y == 2025 && g.entity == .company &&
        (ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 || ek g == "reit")
        then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else { f with run := fun a g p =>
    if (g.year == 2025 || g.year == 2026) && keyed g then f.run a (forDisposals g) p else f.run a g p }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFam y) ++ [coverF m y],
    unsupported := fun args g => m.unsupported args g ++ unsupported y args g }

end EsGlobal.Cover
