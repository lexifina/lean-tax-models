import NzGlobal.Model
import TaxKernel.Global2.ExciseRule
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory excise classification

The optional per-line facts select the product class determined by the excise schedule or state that a statutory
use/destination exemption has already been established. Absent classification and false/absent exemption are neutral.
Only `.excise` charges are taken from the adjusted run; VAT and every other charge remain from the original run.
-/
namespace NzGlobal.ExciseConcepts
open TaxKernel TaxKernel.Global Lean

def consumptionJs (g : CanonGlobal) : List Json := (TaxKernel.K.«consumption».arr g.raw).toList

def adjustedSpend (s : Spend) (j : Json) : Spend :=
  if TaxKernel.K.«exciseExempt».bool j then { s with amount := 0, quantity := 0 }
  else match j.getObjVal? TaxKernel.K.«exciseGood».name with
    | .ok (.str good) => { s with good := Good.ofString good }
    | _ => s

def adjustedJson (j : Json) : Json :=
  if TaxKernel.K.«exciseExempt».bool j then j.setObjVal! TaxKernel.K.«massG».name (toJson (0 : Int)) else j

def align : List Spend → List Json → List Spend
  | s :: ss, j :: js => adjustedSpend s j :: align ss js
  | ss, _ => ss

def active (g : CanonGlobal) : Bool :=
  (consumptionJs g).any fun j => TaxKernel.K.«exciseExempt».bool j || (TaxKernel.K.«exciseGood».str j != "")

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let js := consumptionJs g
  { g with consumption := align g.consumption js,
           raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Json.arr (js.map adjustedJson).toArray) }

/-- National tobacco duty: the signed 24 November 2025 Order, clauses 2/4(2)/4(3),
https://www.customs.govt.nz/media/qkvjprql/excise-and-excise-equivalent-duties-table-tobacco-products-indexation-2025.pdf
"This order comes into force on 1 January 2026";
"replace “$1,272.01” with “$1,309.71”" and
"“$1,812.61” with “$1,866.34” in each place".
EEDT20October2026 PartA99.60.19J/29F,99.65.21B; Sch3cl1/14:
"Cigarettes exceeding in weight 0.8 kg actual tobacco content per 1,000 cigarettes"
and "Cigarettes not exceeding in weight 0.8 kg actual tobacco content per 1,000 cigarettes".
2025/2026 Customs notices publish the respective year's amounts and define
"per kilo tobacco content (KTC)". massG is ACTUAL TOBACCO CONTENT, excluding
paper/filter; quantity is thousandths of a stick. Smoking tobacco's factual
sub identifies ordinary smoking tobacco other than water-pipe,99.65.21B.
Rates exclude GST; the existing basket VAT remains separate. No class or
measurement is inferred. Dates outside calendar2025/2026 remain unread.
This country layer runs after YearPlan; its sourced2026 tobacco charges
replace the carried2025 cigarette amount and the obsolete smoking-C drop.
Source hashes, quotes, conditions and scope are in owners/NZ/TOBACCO_REVIEW.md. -/
def tobaccoKey (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def tobaccoYear (g : CanonGlobal) (x : SpendX) : Option Nat :=
  if !tobaccoKey g then none else
  if x.date == "" then some g.year else
  match x.date.splitOn "-" with
  | [ys,ms,ds] =>
    let y := ys.toNat?.getD 0
    let m := ms.toNat?.getD 0
    let d := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    if ys.length == 4 && ms.length == 2 && ds.length == 2 && (y == 2025 || y == 2026)
        && m >= 1 && m <= 12 && d >= 1 && d <= (days[m-1]?).getD 0 then some y else none
  | _ => none

def tobaccoGood (s : Spend) : Bool := s.good == .cigarettes || s.good == .tobaccoOther
def tobaccoLive (s : Spend) (x : SpendX) : Bool := s.amount > 0 || s.quantity > 0 || x.massG > 0

def tobaccoClass (s : Spend) (x : SpendX) : Bool :=
  if s.good == .cigarettes then
    s.quantity > 0 && x.massG > 0 && (x.sub == "" || x.sub == "tobacco" ||
      (x.sub == "smallCigarettes" && x.massG * 1250 <= s.quantity) ||
      (x.sub == "largeCigarettes" && x.massG * 1250 > s.quantity))
  else s.good == .tobaccoOther && x.massG >= 0 &&
    (x.sub == "smoking" || x.sub == "99.65.21B")

def tobaccoRule (y : Nat) (s : Spend) (x : SpendX) : ExciseRule :=
  let light := s.good == .cigarettes && x.massG * 1250 <= s.quantity
  let item := if light then "99.60.29F" else if s.good == .cigarettes then "99.60.19J" else "99.65.21B"
  let num := if light then (if y == 2026 then 130971 else 127201)
    else (if y == 2026 then 186634 else 181261)
  { good := s.good,
    name := if s.good == .cigarettes then "Excise duty (cigarettes)" else "Excise duty (smoking tobacco)",
    perUnitNum := if light then num else 0, perUnitDen := 100000,
    perKgNum := if light then 0 else num, perKgDen := 100,
    statute := s!"Customs and Excise Act2018 Sch3cl1/14; EEDT PartA{item}; calendar{y}: " ++
      (if light then s!"{num}/100 dollars per1000 tobacco cigarettes, actual tobacco <=0.8g/stick"
       else s!"{num}/100 dollars perkg actual tobacco content") ++
      "; Tobacco Products Indexation Amendment Order2025 cls2/4(2)/4(3); official Customs2025/2026 rate notices; owners/NZ/TOBACCO_REVIEW.md" }

def tobaccoCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if !tobaccoGood s || !tobaccoLive s x || !tobaccoClass s x then [] else
    match tobaccoYear g x with
    | none => []
    | some y => [(tobaccoRule y s x).toCharge y s x]

def tobaccoUnsupported (g : CanonGlobal) : List String :=
  (consumptionX g).flatMap fun (s,x) =>
    if !tobaccoGood s || !tobaccoLive s x then [] else
    if (tobaccoYear g x).isNone then
      ["5121 tobacco grade C: dated event must be valid calendar2025/2026; other dates not read"]
    else if !tobaccoClass s x then
      ["5121 tobacco grade C: cigarette count and actual tobacco-content mass, or other-smoking-tobacco99.65.21B class and actual content mass required; other classes not modelled"]
    else []

/-- EEDT Part A99.20.11A: "Containing more than 14 % vol., fortified by
the addition of spirits or any substance containing spirit";99.20.20L:"Other".
Above that strength, existing sub=fortified/unfortified supplies the factual
class. An unstated class cannot select either tariff. Both2025/2026 keys;
existing dated rates, quantity units and exciseExempt remain unchanged.
Official EEDT20October2026 and2025Order/heldJulyTable, hashes and original
quotes: owners/NZ/LIVE_0148_REVIEW.md. Official current Table:
https://www.customs.govt.nz/media/st0lucax/excise-and-excise-equivalent-duties-table-effective-20-october-2026.pdf -/
def wineUnclassified (s : Spend) (x : SpendX) : Bool :=
  s.good == .wine && s.quantity > 0 && s.abvBp > 1400 &&
    x.sub != "fortified" && x.sub != "unfortified"

def wineAdjusted (g : CanonGlobal) : CanonGlobal :=
  { g with consumption := (consumptionX g).map fun (s,x) =>
      if wineUnclassified s x then { s with quantity := 0 } else s }

def wineUnsupported (g : CanonGlobal) : List String :=
  (consumptionX g).flatMap fun (s,x) =>
    if wineUnclassified s x then
      ["5121 wine grade C: above14% requires fortification class sub=fortified or unfortified; EEDT99.20.11A/20L"]
    else []

def tobaccoCharge (c : Charge) : Bool := c.oecd == .excise &&
  (c.tax == "Excise duty (cigarettes)" || c.tax == "Excise duty (smoking tobacco)")

def wrapFamily (f : Family) : Family :=
  if f.covers.contains .excise then
    { f with run := fun args g previous =>
        let original := f.run args g previous
        let ag := if active g then adjusted g else g
        let wineActive := tobaccoKey g && (consumptionX ag).any (fun (s,x) => wineUnclassified s x)
        let changed := if active g || wineActive then
          f.run args (if wineActive then wineAdjusted ag else ag) previous else original
        if tobaccoKey g then
          original.filter (fun c => c.oecd != .excise) ++
          changed.filter (fun c => c.oecd == .excise && !tobaccoCharge c) ++ tobaccoCharges ag
        else if active g then
          original.filter (fun c => c.oecd != .excise) ++ changed.filter (fun c => c.oecd == .excise)
        else original }
  else f

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily,
    unsupported := fun args g =>
      if !tobaccoKey g then m.unsupported args g else
      ((m.unsupported args g).map (fun n =>
        if n.startsWith "alcohol lines need a strength" &&
            !(wineUnsupported (if active g then adjusted g else g)).isEmpty then
          "alcohol lines need a strength (abvBp); beer and spirits at1.15% or less are not dutiable; wine above14% needs a fortification class"
        else n)).filter (fun n =>
        n != "Excise duty (smoking tobacco): 2026 not modelled (grade C)" &&
        !n.startsWith "smoking tobacco (item 99.65.21B) needs the line's") ++
      tobaccoUnsupported (if active g then adjusted g else g) ++
      wineUnsupported (if active g then adjusted g else g) }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end NzGlobal.ExciseConcepts
