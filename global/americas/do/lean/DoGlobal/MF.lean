import DoGlobal.Model
import DoGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# DO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Dominican Republic, Código Tributario Título II (Ley 11-92 as amended by Ley 253-12, held text `ct_titulo2_wb20250404.txt`; and Ley 30-26 promulgated 18.6.2026, held text `y2026/research/src/do/r3/l3026.txt`).

* Household domestic `interest`: art. 306 bis: interest paid or credited to resident individuals bears 10 % withheld as a single and definitive payment (2025 and 2026).
* Household domestic `dividends`: arts. 299 lit. ñ), 308: 10 % withheld on Dominican-source dividends as a single and definitive payment (2025 and 2026).
* Household `rentalIncome` and `rent` records: rent is renta bruta (art. 283 num. 5)) taxed at the art. 296 scale (2025, and 2026 when no withholding-agent payer is stated); from 18.6.2026 when paid by a withholding agent (`company`, `government`, `bank`, `fund` in `incomePayers.rentalIncome`), 15 % final withholding under art. 309 Párrafo lit. a) as replaced by Ley 30-26 art. 17.
* Household Dominican-source `royalty` (art. 283 num. 6)), `services` / `selfEmployment` (art. 283 nums. 1)-2), art. 309 lit. b)), and `other` income (arts. 268, 283 num. 3)) records in `incomes[]`: cumulatively stacked into `selfEmployment` at the art. 296 scale on both 2025 and 2026, crediting any domestic payment-on-account withheld (`withheld`, art. 316 lit. b)).
* Household foreign-source `dividend` and `interest` records (`foreign = true` in `incomes[]`): taxable under art. 269 (investments and financial gains from abroad; outside art. 308 Dominican-source dividend withholding) at the art. 296 scale, less the foreign income tax credit of art. 316 lit. a) capped at the Dominican tax attributable to those foreign items (2025 and 2026).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace DoGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then ((let pIdx := fun (p : Nat) => if p < h.adults.length then p else 0; let domInt := pos h.interest + isum ((g.incomes.filter (fun r => !r.foreign && r.kind == .interest)).map (fun r => pos r.amount)); let cInt := if 0 < domInt then [charge .pit "Retención sobre intereses a personas físicas (pago único y definitivo)" domInt (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household interest") (statute := "Código Tributario art. 306 bis (Ley 253-12; 2025 and 2026) (10 %)")] else []; let domDiv := pos h.dividends + isum ((g.incomes.filter (fun r => !r.foreign && r.kind == .dividend)).map (fun r => pos r.amount)); let cDiv := if 0 < domDiv then [charge .pit "Retención sobre dividendos (pago único y definitivo)" domDiv (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household dividends") (statute := "Código Tributario arts. 299 lit. ñ), 308 (Ley 253-12; 2025 and 2026) (10 %)")] else []; let rp := payerOf g "rentalIncome"; let whtAgentRent26 := m.year == 2026 && DoGlobal.Y2026.Capital.after3026 g && (rp == "company" || rp == "government" || rp == "bank" || rp == "fund"); let cRentFinal := if whtAgentRent26 && 0 < h.rentalIncome then [charge .pit "Retención sobre alquileres pagados por agente de retención (pago único y definitivo)" (pos h.rentalIncome) (fun y => pct 10000 (pos y)) (fun y => pct 1500 y) (eventTag := some .householdRent) (statute := "Código Tributario art. 309 Párrafo lit. a) as replaced by Ley 30-26 art. 17 (from 18.6.2026): 15 % pago único y definitivo")] else []; let rRecs := g.incomes.filter (fun r => !r.foreign && r.kind == .rent); let aRent := (if whtAgentRent26 then [] else split g h.rentalIncome) ++ rRecs.map (fun r => (pIdx r.person, pos r.amount)); let wRent := isum (rRecs.map (fun r => pos r.withheld)); let cRent := if aRent.any (0 < ·.2) then [flatCharge .pit "Impuesto sobre la renta: alquileres (escala del art. 296)" (pos (stackedFrom m args g "selfEmployment" [] aRent - wRent)) (eventTag := some .householdRent) (statute := "Código Tributario arts. 283 num. 5), 296, 316 lit. b) (2025 and 2026)") (base := sumInts (aRent.map (·.2)))] else []; let prev1 := aRent; let royRecs := g.incomes.filter (fun r => !r.foreign && r.kind == .royalty); let aRoy := royRecs.map (fun r => (pIdx r.person, pos r.amount)); let wRoy := isum (royRecs.map (fun r => pos r.withheld)); let cRoy := if aRoy.any (0 < ·.2) then [flatCharge .pit "Impuesto sobre la renta: regalías (escala del art. 296)" (pos (stackedFrom m args g "selfEmployment" prev1 aRoy - wRoy)) (event := "household royalties") (statute := "Código Tributario arts. 283 num. 6), 296, 316 lit. b) (2025 and 2026)") (base := sumInts (aRoy.map (·.2)))] else []; let prev2 := prev1 ++ aRoy; let srvRecs := g.incomes.filter (fun r => !r.foreign && (r.kind == .services || r.kind == .selfEmployment)); let aSrv := srvRecs.map (fun r => (pIdx r.person, pos r.amount)); let wSrv := isum (srvRecs.map (fun r => pos r.withheld)); let cSrv := if aSrv.any (0 < ·.2) then [flatCharge .pit "Impuesto sobre la renta: servicios independientes y honorarios (escala del art. 296)" (pos (stackedFrom m args g "selfEmployment" prev2 aSrv - wSrv)) (event := "household services") (statute := "Código Tributario arts. 283 nums. 1)-2), 296, 309 lit. b), 316 lit. b) (2025 and 2026)") (base := sumInts (aSrv.map (·.2)))] else []; let prev3 := prev2 ++ aSrv; let othRecs := g.incomes.filter (fun r => !r.foreign && r.kind == .other); let aOth := othRecs.map (fun r => (pIdx r.person, pos r.amount)); let wOth := isum (othRecs.map (fun r => pos r.withheld)); let cOth := if aOth.any (0 < ·.2) then [flatCharge .pit "Impuesto sobre la renta: otras rentas gravables (escala del art. 296)" (pos (stackedFrom m args g "selfEmployment" prev3 aOth - wOth)) (event := "household other income") (statute := "Código Tributario arts. 268, 283 num. 3), 296, 316 lit. b) (2025 and 2026)") (base := sumInts (aOth.map (·.2)))] else []; let prev4 := prev3 ++ aOth; let fInv := g.incomes.filter (fun r => r.foreign && (r.kind == .dividend || r.kind == .interest)); let aFinv := fInv.map (fun r => (pIdx r.person, pos r.amount)); let cFinv := if aFinv.any (0 < ·.2) then (let domTax := stackedFrom m args g "selfEmployment" prev4 aFinv; let fCr := min domTax (isum (fInv.map (fun r => pos r.withheld))); [flatCharge .pit "Impuesto sobre la renta: inversiones y ganancias financieras del exterior (crédito art. 316 a))" (pos (domTax - fCr)) (event := "foreign investment income") (statute := "Código Tributario arts. 269, 283, 296, 316 lit. a) (2025 and Ley 30-26 art. 12 for 2026)") (base := sumInts (aFinv.map (·.2)))]) else []; cInt ++ cDiv ++ cRentFinal ++ cRent ++ cRoy ++ cSrv ++ cOth ++ cFinv)) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: DoGlobal.dated
def before : DatedModel := DoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end DoGlobal.MF
