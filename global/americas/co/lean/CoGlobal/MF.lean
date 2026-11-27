import CoGlobal.Model
import CoGlobal.CxxConcepts
import CoGlobal.Y2026.Model
import CoGlobal.CxeConcepts
import CoGlobal.HouseholdConcepts
import CoGlobal.EmployeeContributions
import TaxKernel.Global2

/-!
# CO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Self-employed contributions (2025): an independent worker pays 16 % pension and 12.5 % health contributions on a base of 40 % of the income (Ley 1955 de 2019 art. 244), at least one and at most 25 monthly minimum wages (Ley 100 de 1993 art. 18, 19, 204; SMMLV 2025 COP 1,423,500); the solidarity fund surcharge above 4 SMMLV and occupational-risk insurance are not included. The 2026 key keeps its own figures (its minimum wage not re-read here). 2026 (MF4): the same rule with SMMLV 2026 COP 1,750,905 (Decreto 1469 de 2025 art. 1, as cited in the model's Y2026/Social.lean).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CoGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

/-- Ley 2277/2022 art. 89: assess each month on its net income and apply the 40% minimum IBC.
Ley 100/1993 arts. 18–20 and 204: ordinary pension and health, before solidarity. -/
def dividendRentierBase (minimum net : Int) : Int :=
  if net < minimum then 0 else min (25 * minimum) (max minimum (pct 4000 net))

def dividendRentierAmount (base : Int) : Int := pct 1600 base + pct 1250 base

/-- `coDividendRentierMonthlyNet` supplies Jan–Dec amounts for one ordinary independent
rentier subject to both contributions. The amounts follow the applicable accrual or
receipt basis and are net of documented costs. Do not infer months from the annual
dividend total, or assess this isolated profile on mixed contributions. -/
def dividendRentierCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  let h := g.household
  if m.year != "2025" && m.year != "2026" then [] else
  match h.adults with
  | [adult] =>
    if adult.wages != 0 || adult.selfEmployment != 0 || adult.pension != 0 || h.interest != 0 ||
        h.rentalIncome != 0 || h.capitalGains != 0 || !g.incomes.isEmpty then [] else
    let netMonths := (g.raw.getObjVal? "coDividendRentierMonthlyNet").bind
      (fun value => value.getArr?.bind (fun values => values.toList.mapM Json.getInt?))
    match netMonths with
    | .error _ => []
    | .ok months =>
      if months.length != 12 || months.any (fun net => net < 0) || months.sum > h.dividends then [] else
      let minimum := EmployeeContributions.minimumWage (if m.year == "2026" then 2026 else 2025)
      months.zipIdx.filterMap fun (net, month) =>
        if net < minimum then none else
        some (charge .sscSelf "Aportes ordinarios a pensión y salud sobre dividendos" net
          (dividendRentierBase minimum) dividendRentierAmount
          (event := s!"adult 1, month {month + 1}") (level := .social)
          (statute := "Ley 2277 de 2022 art. 89; Ley 100 de 1993 arts. 18–20 y 204"))
  | _ => []

/-- `coOrdinaryIndependentServiceTwelveMonths` confirms an ordinary independent
personal-services contract, twelve equal full contribution months, its value
excluding VAT, and no concurrent pension contribution bases. -/
def independentServiceSolidarity (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if (m.year != "2025" && m.year != "2026") ||
      !boolField g.raw "coOrdinaryIndependentServiceTwelveMonths" then [] else
  match g.household.adults with
  | [adult] =>
    if adult.wages != 0 || adult.pension != 0 || adult.selfEmployment <= 0 ||
        adult.selfEmployment % 12 != 0 || !g.incomes.isEmpty then [] else
    let minimum := EmployeeContributions.minimumWage (if m.year == "2026" then 2026 else 2025)
    let monthlyIbc := min (25 * minimum) (max minimum (pct 4000 (adult.selfEmployment / 12)))
    if monthlyIbc < 4 * minimum then [] else
    [charge .sscSelf "Cotización adicional del 1 % al Fondo de Solidaridad Pensional" (12 * monthlyIbc)
       id (fun annualIbc => 12 * pct 100 (annualIbc / 12)) (event := "adult 1") (level := .social)
       (statute := "Ley 100 de 1993 art. 27(1)(a), 27(2)(b); Ley 2277 de 2022 art. 89")]
  | _ => []

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  dividendRentierCharges m g ++ independentServiceSolidarity m g ++
  (if (m.year == "2025") then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then some (charge .sscSelf "Aportes a pensión (16 %) y salud (12,5 %) de trabajadores independientes" (pos a.selfEmployment) (fun y => min 427050000 (max 17082000 (pct 4000 (pos y)))) (fun y => pct 2850 y) (event := s!"adult {i + 1}") (level := .social) (statute := "Ley 100 de 1993 art. 20, 204; Ley 1955 de 2019 art. 244 (IBC 40 % of income, at least 1 and at most 25 SMMLV); SMMLV 2025 COP 1,423,500 (Decreto 1572 de 2024)")) else none) else [])
  ++ (if (m.year == "2026") then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then some (charge .sscSelf "Aportes a pensión (16 %) y salud (12,5 %) de trabajadores independientes" (pos a.selfEmployment) (fun y => min 525271500 (max 21010860 (pct 4000 (pos y)))) (fun y => pct 2850 y) (event := s!"adult {i + 1}") (level := .social) (statute := "Ley 100 de 1993 art. 20, 204; Ley 1955 de 2019 art. 244 (IBC 40 % of income, at least 1 and at most 25 SMMLV); SMMLV 2026 COP 1,750,905 (Decreto 1469 de 2025 art. 1, D.O. 53.350)")) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  let unsupported := fun args g => m.unsupported args g ++
    (if (independentServiceSolidarity m g).isEmpty then [] else
      ["Independent personal services: 1 % solidarity component only; higher subsistence tiers and PILA payment rounding not modelled for this profile."])
  { m with families := m.families ++ [family m], unsupported }

-- base: CoGlobal.dated
def before : DatedModel := CoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end CoGlobal.MF
