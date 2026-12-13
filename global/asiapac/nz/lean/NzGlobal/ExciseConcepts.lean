import NzGlobal.Sub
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
  if x.date == TaxKernel.Global.DateIn.absent then some g.year else
  match x.date.text.splitOn "-" with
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
    s.quantity > 0 && x.massG > 0 && (NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.unstated || NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.«tobacco» ||
      (NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.«smallCigarettes» && x.massG * 1250 <= s.quantity) ||
      (NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.«largeCigarettes» && x.massG * 1250 > s.quantity))
  else s.good == .tobaccoOther && x.massG >= 0 &&
    (NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.«smoking» || NzGlobal.NzSub.ofText x.sub == NzGlobal.NzSub.«99.65.21B»)

def tobaccoRule (y : Nat) (s : Spend) (x : SpendX) : ExciseRule :=
  let light := s.good == .cigarettes && x.massG * 1250 <= s.quantity
  let item := if light then "99.60.29F" else if s.good == .cigarettes then "99.60.19J" else "99.65.21B"
  let num := if light then (if y == 2026 then 130971 else 127201)
    else (if y == 2026 then 186634 else 181261)
  { good := s.good,
    name := if s.good == .cigarettes then "Excise duty (cigarettes)" else "Excise duty (smoking tobacco)",
    chargeId := some (if s.good == .cigarettes then NzGlobal.ChargeIds.ExciseDutyCigarettes else NzGlobal.ChargeIds.ExciseDutySmokingTobacco),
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
    NzGlobal.NzSub.ofText x.sub != NzGlobal.NzSub.«fortified» && NzGlobal.NzSub.ofText x.sub != NzGlobal.NzSub.«unfortified»

def wineAdjusted (g : CanonGlobal) : CanonGlobal :=
  { g with consumption := (consumptionX g).map fun (s,x) =>
      if wineUnclassified s x then { s with quantity := 0 } else s }

def wineUnsupported (g : CanonGlobal) : List String :=
  (consumptionX g).flatMap fun (s,x) =>
    if wineUnclassified s x then
      ["5121 wine grade C: above14% requires fortification class sub=fortified or unfortified; EEDT99.20.11A/20L"]
    else []

/-- L057 (reviewer D16 2026-12-12): a tobacco excise charge, by typed id (`NzGlobal.ChargeIds`), not by its printed tax
text: the two makers of these charges (`NzGlobal.Consumption.nzOther`, `tobaccoRule`) set the ids; the `#guard`s at the
end of this file check that the ids select the same charges as the former text test on a probe. -/
def tobaccoCharge (c : Charge) : Bool := c.oecd == .excise &&
  (c.isId NzGlobal.ChargeIds.ExciseDutyCigarettes || c.isId NzGlobal.ChargeIds.ExciseDutySmokingTobacco)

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

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16): household lines of 2025 and 2026 with cigarettes (light and heavy sticks) and smoking tobacco,
with and without the tobacco-content mass and class, and a company line. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["{\"good\":\"cigarettes\",\"amount\":1500,\"quantity\":20000,\"massG\":14}",
      "{\"good\":\"cigarettes\",\"amount\":1500,\"quantity\":20000,\"massG\":40,\"sub\":\"tobacco\"}",
      "{\"good\":\"cigarettes\",\"amount\":1500,\"quantity\":20000}",
      "{\"good\":\"tobaccoOther\",\"amount\":900,\"quantity\":50,\"massG\":50,\"sub\":\"smoking\"}",
      "{\"good\":\"tobaccoOther\",\"amount\":900,\"quantity\":50,\"massG\":50}",
      "{\"good\":\"tobaccoOther\",\"amount\":900,\"quantity\":50}"].map fun c =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"consumption\":[{c},\{\"good\":\"beer\",\"amount\":500,\"quantity\":10000,\"abvBp\":500},\{\"good\":\"petrol\",\"amount\":800,\"quantity\":100000}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

/-- the former text test, kept for the `#guard`s only -/
private def d16TobaccoText (c : Charge) : Bool := c.oecd == .excise &&
  (c.tax == "Excise duty (cigarettes)" || c.tax == "Excise duty (smoking tobacco)")

-- provenance: property (L057 reviewer D16: on d16Probe the typed tobacco test selects the same charges as the former text test, on every charge of every family of the base model and of the wrapped families, and on every charge tobaccoCharges makes; both taxes occur)
#guard d16Probe.length == 12 && d16Probe.all fun g =>
  ((NzGlobal.model.families.flatMap fun f => f.run [] g [] ++ (wrapFamily f).run [] g []) ++ tobaccoCharges (if active g then adjusted g else g)).all fun c =>
    tobaccoCharge c == d16TobaccoText c
#guard let fs := d16Probe.flatMap fun g => NzGlobal.model.families.flatMap fun f => f.run [] g []
  let ts := d16Probe.flatMap fun g => tobaccoCharges (if active g then adjusted g else g)
  [NzGlobal.ChargeIds.ExciseDutyCigarettes, NzGlobal.ChargeIds.ExciseDutySmokingTobacco].all fun i => fs.any (·.isId i) && ts.any (·.isId i)

end L057D16

section O6CPins
/-! O6C 13 Dec 2026: exact-value pins of the 2026 tobacco rates and the 0.8 g/stick boundary.
Source: Customs 2026 indexed-amount notice (owners/NZ/sources/customs_tobacco_notice_2026.txt, sha256 891c136f…):
"not exceeding in weight 0.8 kg actual tobacco content per 1,000 cigarettes ... $1,309.71 per 1,000 cigarettes";
"exceeding in weight 0.8 kg actual tobacco content per 1,000 cigarettes ... $1,866.34 per KTC" (in force 1 Jan 2026). -/
private def o6cCig (q m : Int) (sub : String := "") : Spend × SpendX :=
  ({ good := .cigarettes, amount := 1, quantity := q }, { massG := m, sub := sub })
private def o6cDue (q m : Int) : Int := let p := o6cCig q m; ((tobaccoRule 2026 p.1 p.2).toCharge 2026 p.1 p.2).due
-- provenance: statute (Customs notice 2026: 12,345 sticks (quantity 12,345,000 thousandths) with 9,876 g = 0.8 g/stick exactly (9876*1250 = 12,345,000), light class: 12,345,000*130971/10^8 = 16,168.37 -> 16168; 9,877 g exceeds 0.8 g/stick: 9.877 kg * 1,866.34 = 18,433.84 -> 18433)
#guard o6cDue 12345000 9876 == 16168
#guard o6cDue 12345000 9877 == 18433
-- provenance: statute (Customs notice 2026 $1,309.71/1000 sticks: 12,345.678 sticks, 1,000 g (0.081 g/stick): 12,345,678*130971/10^8 = 16,169.25 -> 16169)
#guard o6cDue 12345678 1000 == 16169
-- provenance: statute (0.8 kg per 1,000 cigarettes boundary in the stated-class test: "smallCigarettes" holds at 9,876 g for 12,345 sticks, not at 9,877 g; "largeCigarettes" the reverse)
#guard (let p := o6cCig 12345000 9876 "smallCigarettes"; tobaccoClass p.1 p.2) == true
#guard (let p := o6cCig 12345000 9877 "smallCigarettes"; tobaccoClass p.1 p.2) == false
#guard (let p := o6cCig 12345000 9877 "largeCigarettes"; tobaccoClass p.1 p.2) == true
#guard (let p := o6cCig 12345000 9876 "largeCigarettes"; tobaccoClass p.1 p.2) == false
-- provenance: statute (EEDT 20 Oct 2026 wine heading 99.20.11A "exceeding 14% volume of alcohol" needs the fortified/unfortified class; 14.00 % (1400 bp) is in the lower item, 14.01 % is not)
#guard wineUnclassified { good := .wine, amount := 30, quantity := 750, abvBp := 1400 } {} == false
#guard wineUnclassified { good := .wine, amount := 30, quantity := 750, abvBp := 1401 } {} == true
end O6CPins

end NzGlobal.ExciseConcepts
