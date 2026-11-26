import ArGlobal.Model
import ArGlobal.CxxConcepts
import ArGlobal.CxxConcepts
import ArGlobal.Y2026.Model
import ArGlobal.CxeConcepts
import ArGlobal.HouseholdConcepts
import TaxKernel.Global2

/-!
# AR: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Argentina, Ley de Impuesto a las Ganancias (t.o. 2019).

* Household `dividends`: impuesto cedular of 7 % on dividends and profit distributions of Argentine companies to resident individuals (art. 97), withheld by the company.
* Household `interest`: interest on deposits in Argentine financial institutions is exempt (art. 26 h); other interest is cedular income at 5 % (pesos without adjustment clause, art. 95 a). The aggregate is taxed when `incomePayers.interest.payer` is company, individual, fund or other. The special cedular deduction of art. 99 is not applied (amounts above it).
* Company `disposals`: Argentina: every result of a company, including gains on the sale of property and shares, is a ganancia taxed at the corporate rates (LIG art. 2 inc. 2, 73); a net loss is not set off here (specific share losses only offset share gains).
* Company `dividendsReceived`: LIG (t.o. 2019; art. 68 of the text `lig_actualizado.txt`): dividends are not computable by their recipients in determining their net income.

* Adults' `pension` (MF6): jubilaciones and pensiones are fourth-category income (art. 82 (c)); the deductions of art. 30 (a), (b) and (c) 2 (3,8 times (a), with the twelfth) apply as to wages, and the deduccion especifica of eight haberes minimos garantizados per month of the year replaces (a) and (c) when it is larger, for a person whose other net income does not exceed (a) (the Bienes Personales condition is not read; the twelfth is not added to the deduccion especifica: reading). The pension's tax is the person's tax with the pension less the model's tax without it. Annual amounts: ARCA tables 2025 (29.194.257,68) and 2026 (to October, November and December at October's haber).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ArGlobal.MF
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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then (let x := h.dividends + isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount)); if 0 < x then [charge .pit "Impuesto cedular sobre dividendos (7 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 700 y) (event := "household dividends") (statute := "LIG art. 97 (7 %)")] else []) else [])
  ++ (if true then ((let x := h.interest; if 0 < x && otherPayer g "interest" then (let t := stackedFrom m args g "wages" [] (split g x); if 0 < t then [flatCharge .pit "Impuesto a las ganancias sobre intereses (escala art. 94)" t (event := "household interest") (statute := "LIG art. 48 a), art. 94 (scale; second-category income stacked on the income already there); arts. 95 and 96 (impuesto cedular) repealed from fiscal period 2020 by Ley 27.541 art. 32; deposits in Argentine financial institutions exempt (art. 26 h)")] else []) else [])) else [])
  ++ (if (m.year == "2025") then (let c := m.route g;
  let n := c.adults.length;
  if c.adults.all (fun a => a.pension ≤ 0) then [] else
  let share := fun (x : Int) (i : Nat) => if n = 1 then x else if i = 0 then half1 x else half2 x;
  let w5 := (c.bool? "w5Contrib").getD true;
  let espec : Int := 2919425768;
  let lowB := fun (j : Nat) (withP : Bool) => ((c.adults[j]?).map (fun a => c.married && decide ((a.wages + a.selfEmployment + (if withP then pos a.pension else 0)) * 100 - ArTax.wageContrib a.wages w5 ≤ ArTax.mni))).getD false;
  let ptp := fun (wages self rental pension : Int) (married : Bool) (kids : Nat) =>
    (let w := wages * 100;
     let p := pos pension * 100;
     let contrib := if w5 then divR .halfUp (ArTax.contribRate * ArTax.sipaBase w) BP else divR .halfUp (ArTax.contribRate * w) BP;
     let net := w - contrib + p + self * 100 + rental * 100;
     let famB := (if married then ArTax.conyuge else 0) + ArTax.hijo * (kids : Int);
     let esp := if 0 < wages ∨ 0 < p then min ArTax.especial2 (pos (w - contrib) + p) else 0;
     let reg := ArTax.mni + famB + esp + (if 0 < wages ∨ 0 < p then divR .down (ArTax.mni + famB + esp) 12 else 0);
     let other := pos (w - contrib) + self * 100 + rental * 100;
     let ded := if 0 < p ∧ other ≤ ArTax.mni ∧ ArTax.mni + esp < espec then espec + famB else reg;
     ArTax.sched.tax (Rule.mk .halfUp 1) (pos (net - ded)));
  let rows := c.adults.zip (List.range n);
  let kidsOf := fun (i : Nat) => if i = 0 then c.childrenUnder 18 else 0;
  let withP := sumInts (rows.map fun (a, i) => ptp a.wages a.selfEmployment (share c.rentalIncome i) a.pension (lowB (1 - i) true) (kidsOf i));
  let without := sumInts (rows.map fun (a, i) => (ArTax.personTax a.wages a.selfEmployment (share c.rentalIncome i) (lowB (1 - i) false) (kidsOf i) w5).1);
  let amt := divR .halfUp withP 100 - divR .halfUp without 100;
  if 0 < amt then [flatCharge .pit "Impuesto a las ganancias: jubilaciones y pensiones (art. 82 c)" amt (event := "pensions") (statute := "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2025 (ANSES Res. 1247/2024 to 359/2025): 29.194.257,68") (base := sumInts (c.adults.map fun a => pos a.pension))] else []) else [])
  ++ (if (m.year == "2026") then (let c := m.route g;
  let n := c.adults.length;
  if c.adults.all (fun a => a.pension ≤ 0) then [] else
  let share := fun (x : Int) (i : Nat) => if n = 1 then x else if i = 0 then half1 x else half2 x;
  let w5 := (c.bool? "w5Contrib").getD true;
  let espec : Int := 3858087952;
  let lowB := fun (j : Nat) (withP : Bool) => ((c.adults[j]?).map (fun a => c.married && decide ((a.wages + a.selfEmployment + (if withP then pos a.pension else 0)) * 100 - ArTax26.wageContrib a.wages w5 ≤ ArTax26.mni))).getD false;
  let ptp := fun (wages self rental pension : Int) (married : Bool) (kids : Nat) =>
    (let w := wages * 100;
     let p := pos pension * 100;
     let contrib := if w5 then divR .halfUp (ArTax26.contribRate * ArTax26.sipaBase w) BP else divR .halfUp (ArTax26.contribRate * w) BP;
     let net := w - contrib + p + self * 100 + rental * 100;
     let famB := (if married then ArTax26.conyuge else 0) + ArTax26.hijo * (kids : Int);
     let esp := if 0 < wages ∨ 0 < p then min ArTax26.especial2 (pos (w - contrib) + p) else 0;
     let reg := ArTax26.mni + famB + esp + (if 0 < wages ∨ 0 < p then divR .down (ArTax26.mni + famB + esp) 12 else 0);
     let other := pos (w - contrib) + self * 100 + rental * 100;
     let ded := if 0 < p ∧ other ≤ ArTax26.mni ∧ ArTax26.mni + esp < espec then espec + famB else reg;
     ArTax26.sched.tax (Rule.mk .halfUp 1) (pos (net - ded)));
  let rows := c.adults.zip (List.range n);
  let kidsOf := fun (i : Nat) => if i = 0 then c.childrenUnder 18 else 0;
  let withP := sumInts (rows.map fun (a, i) => ptp a.wages a.selfEmployment (share (if ArTax26.rentTaxable c then c.rentalIncome else 0) i) a.pension (lowB (1 - i) true) (kidsOf i));
  let without := sumInts (rows.map fun (a, i) => (ArTax26.personTax a.wages a.selfEmployment (share (if ArTax26.rentTaxable c then c.rentalIncome else 0) i) (lowB (1 - i) false) (kidsOf i) w5).1);
  let amt := divR .halfUp withP 100 - divR .halfUp without 100;
  if 0 < amt then [flatCharge .pit "Impuesto a las ganancias: jubilaciones y pensiones (art. 82 c)" amt (event := "pensions") (statute := "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2026 (ANSES Res. 381/2025 to 284/2026: 31.608.903,36 to October; November and December at October's haber 435.748,51)") (base := sumInts (c.adults.map fun a => pos a.pension))] else []) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  (if true then pct 10000 (pos (isum (g.disposals.map fun d => d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs))) else 0)

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: ArGlobal.dated
def before : DatedModel := ArGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ArGlobal.MF
