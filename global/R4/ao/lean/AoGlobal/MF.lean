import AoGlobal.Model
import AoGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Angola, Código do Imposto sobre a Aplicação de Capitais (Decreto Legislativo Presidencial 2/14), art. 9.º, 27.º.

* Household `dividends` and `interest`: IAC at 10 % (dividends, art. 9.º n.º 1 a); bank deposit interest, art. 9.º n.º 1 j); art. 27.º n.º 2): the model's own `incomes` families, run on the aggregate.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace AoGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- Decreto Presidencial n.º 97/22 de 2 de Maio (Diário da República I Série n.º 77, p. 2991; exchange/law/AO), arts.
8.º, 9.º: « o cálculo do montante das contribuições dos trabalhadores por conta própria tem por base a remuneração
mensal declarada no momento da sua inscrição »; « A taxa contributiva ... na modalidade contributiva e de cobertura de
prestações obrigatória, é de 8% do montante da remuneração declarada »; « 11% ... caso o trabalhador por conta própria
opte pela modalidade contributiva e de prestações alargada ». Read per adult: `declaredRemuneration` (the monthly
amount declared to the INSS), `contributionMonths` (default 12) and `aoExtendedScheme` (true: 11 %). No declared amount:
no charge (the base is the declaration, not the taxable profit). -/
def ownAccount (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.filterMap fun (a, i) =>
    let dr := pos (TaxKernel.K.«declaredRemuneration».int a)
    let months := min 12 (pos (TaxKernel.K.«contributionMonths».int a 12))
    let bp : Int := if TaxKernel.K.«aoExtendedScheme».bool a then 1100 else 800
    if dr ≤ 0 || months ≤ 0 then none else
    some (flatCharge .sscSelf "INSS own-account worker contribution" (pct bp (dr * months))
      (event := s!"adult {i + 1}") (base := dr * months)
      (statute := "Decreto Presidencial n.º 97/22 arts. 8.º, 9.º n.º 1-2: 8 % (11 % extended scheme) of the declared monthly remuneration"))

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  ownAccount g ++
  (if true && (true) then viaRecord m args g "1100 Imposto sobre a Aplicação de Capitais on dividends (10 %)" .dividend (h.dividends) "household dividends" else [])
  ++ (if true && (true) then viaRecord m args g "1100 Imposto sobre a Aplicação de Capitais on bank deposit interest (10 %)" .interest (h.interest) "household interest" else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

def dated : DatedModel := { AoGlobal.dated with base := withMF AoGlobal.dated.base, years := AoGlobal.dated.years.map withMF }

end AoGlobal.MF
