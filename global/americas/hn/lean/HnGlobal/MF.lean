import HnGlobal.Model
import HnGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# HN: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Honduras, Ley del Impuesto sobre la Renta (Decreto 25 of 1963) as reformed by Decreto 17-2010 (held OCR text `sar_decreto17-2010.txt`).

* Household `dividends`: 10 % withheld on dividends and other profit distributions to natural or legal persons, single and definitive.
* Household `interest`: Decreto 110-93 arts. 9-12 governs specified instruments and savings-account conditions; current article 12 and instrument/balance facts remain unpriced.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace HnGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw TaxKernel.K.«adults».name
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (intField a TaxKernel.K.«wages».name + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw TaxKernel.K.«adults».name
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (intField a TaxKernel.K.«selfEmployment».name + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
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
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/- Decreto 110-93, Ley de Simplificación de la Administración Tributaria,
TSC official copy modified 16 Aug 2012, arts. 9-12; SHA256
9cca8ae77f84987dfce87b1b0e7e9ad950515c59a919cfa039ba291c4ed0fa14.
Art. 9: "títulos valores ... sector privado no bancario ... operaciones bursátiles"
and "depósitos en cuentas de ahorros ... instituciones financieras autorizadas",
"tarifa del diez por ciento (10%) ... total de dichas rentas".
Art. 11 excludes interest actually taxed under art. 9 from other income; art. 12
has an average-savings-balance exception and an art. 22 cross-reference.
Generic interest supplies neither instrument nor average-account-balance facts.
The original amount/rule is not carried to 2025/2026 without the current art. 12.
Official URL and version limits: owners/HN/FIXES.md. -/
def interestAmount (g : CanonGlobal) : Int :=
  pos (g.household.interest + isum ((g.incomes.filter (·.kind == .interest)).map (·.amount)))

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then (let x := h.dividends + isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount)); if 0 < x then [charge .pit "Impuesto sobre dividendos (10 %, único y definitivo)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household dividends") (statute := "Ley ISR art. 5 as reformed by Decreto 17-2010 (10 %)")] else []) else [])
  -- Decreto 110-93 arts. 9-12: qualifying interest treatment remains unpriced.

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family m],
    unsupported := fun args g => m.unsupported args g ++
      (if !g.companyOnly && interestAmount g > 0 then
        ["1100 household interest: treatment unpriced under Decreto 110-93 arts. 9-12, Ley de Simplificación de la Administración Tributaria. Covered instrument, authorised institution, annual average savings balances and the current art. 12 are not established; a gross 10% charge is not reported as final."]
       else []) }

-- base: HnGlobal.dated
def before : DatedModel := HnGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end HnGlobal.MF
