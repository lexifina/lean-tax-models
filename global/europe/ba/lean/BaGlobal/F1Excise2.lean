import TaxKernel.Global2

/-!
# BA 2: Akcize (Zakon o akcizama u BiH) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. PwC BiH pages last reviewed 23.9.2026; state, FBiH and RS act lists 2025-26 screened.
2025: cigarettes: 42 % of the retail price + BAM 1,65 per pack of 20 (Zakon o akcizama u BiH, not amended in 2025-26 per the state act lists; PwC BiH 23.9.2026; the 2025 record's BAM 0,75 is an erratum)
2026: unchanged in 2026: no amendment of the Zakon o akcizama u BiH in the state lists 2025-26; PwC 23.9.2026 "no significant changes to tax rates or base calculation rules"
Parameters:
* cigarettes: ad valorem on retail price + specific per pack of 20: {'per': '0.0825', 'adv': '42'} (2025) -> {'per': '0.0825', 'adv': '42'} (2026); Zakon o akcizama u BiH

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BaGlobal.F1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Akcize (Zakon o akcizama u BiH) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .cigarettes, name := "Akcize na cigarete", perUnitNum := 33, perUnitDen := 400, adValoremBp := 4200, valueBase := .retail, statute := "Zakon o akcizama u BiH: 42 % of the retail price + BAM 1,65 per pack of 20 (BAM 0,0825 a cigarette; PwC 23.9.2026)" }]

def rules26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Akcize na cigarete", perUnitNum := 33, perUnitDen := 400, adValoremBp := 4200, valueBase := .retail, statute := "Zakon o akcizama u BiH: 42 % of the retail price + BAM 1,65 per pack of 20 (BAM 0,0825 a cigarette; PwC 23.9.2026)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 Akcize (Zakon o akcizama u BiH): the yearly minimum excise per pack (UIO Board decision) was not read: a lower bound"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 Akcize (Zakon o akcizama u BiH): the excise on petroleum products (BAM 0,30-0,40 a litre by product) is not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .tobaccoOther) then ["5121 Akcize (Zakon o akcizama u BiH): the excise on alcohol and other tobacco (rates by product given as ranges) is not modelled"] else [])

/-- Official UIO ExciseLaw49/09 arts8-9,15,17-19,30; amendment60/14art1;
91/17art7 replaces35; UIOBoardDecision84/24arts1-3 applicable1Jan2025.
https://www.uino.gov.ba/portal/bs/propisi/porezi/ (linked primary statutes and decision).
Named categories establish producer/ingredient, road-fuel measurement, or all relief conditions. -/
def qualifiedDue25 (s : Spend) (x : SpendX) : Option Int :=
  if s.good == .cigarettes && s.quantity > 0 then
    some (divR .down (max (pos s.amount * 4200000 + s.quantity * 825) (s.quantity * 1790)) 10000000)
  else if [Good.beer, .wine, .spirits].contains s.good &&
      ["actualExport", "diplomaticReciprocityAct"].contains x.sub then some 0
  else if s.good == .spirits && x.sub == "registeredProductionInput" then some 0
  else if s.good == .beer && x.sub == "standardProducer" then
    some (divR .down (pos s.quantity * 25) 100000)
  else if s.good == .beer && x.sub == "certifiedSmallProducer" then
    some (divR .down (pos s.quantity * 20) 100000)
  else if s.good == .wine && x.sub == "grapeWine" then
    some (divR .down (pos s.quantity * 25) 100000)
  else if s.good == .spirits && ["standardSpirits", "naturalFruitRakija"].contains x.sub then
    some (divR .down (pos s.quantity * pos s.abvBp * (if x.sub == "naturalFruitRakija" then 8 else 15)) 10000000)
  else if s.good == .petrol && ["unleadedRoad15C", "leadedRoad15C"].contains x.sub then
    some (divR .down (pos s.quantity * (if x.sub == "unleadedRoad15C" then 75 else 80)) 100000)
  else if s.good == .diesel && x.sub == "road15C" then
    some (divR .down (pos s.quantity * 70) 100000)
  else none

def family25 : Family :=
  { name := name, covers := [.excise], run := fun _ g _ =>
    (consumptionX g).flatMap fun (s, x) =>
      match (if g.year == 2025 then qualifiedDue25 s x else none) with
      | some due => [charge .excise "Akciza i putarina (utvrdjena kategorija)" s.quantity id
          (fun _ => due) (bearer := .consumer)
          (statute := "ExciseLaw49/09arts15,17-19,30,35;60/14art1;91/17art7;UIODecision84/24arts1-3(2025); https://www.uino.gov.ba/portal/bs/propisi/porezi/")]
      | none => (rules25.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x) }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String :=
  lacking rules25 g ++
  (if (consumptionX g).any (fun (s, x) => [Good.petrol, .diesel, .heatingOil, .beer, .wine, .spirits, .tobaccoOther].contains s.good && (qualifiedDue25 s x).isNone) then
    ["5121: unclassified products require statutory producer, ingredient, fuel-grade or relief facts; other tobacco is not yet computed"] else [])
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":1000000,\"good\":\"cigarettes\"}]}") == [2602]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":0,\"good\":\"cigarettes\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":0,\"good\":\"cigarettes\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":1000000,\"good\":\"cigarettes\"}]}") == [2602]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":0,\"good\":\"cigarettes\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":6000,\"quantity\":0,\"good\":\"cigarettes\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end BaGlobal.F1Excise2
