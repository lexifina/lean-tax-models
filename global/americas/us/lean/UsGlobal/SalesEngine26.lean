import UsGlobal.UsState
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.Sub

/-!
# United States: 2026 state sales and use, vehicle and real-estate transfer taxes, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices, from one `SalesParams` record per state (schema
`uscov/nonincome/sales/SCHEMA.md`; records generated into `UsGlobal/SalesParams26.lean`; a state is in the
table only when its worked cases match on a kept build):

* **sales and use tax (5112)** on each `consumption` line of the state (its `region` when a two-letter state code, else
  the household `usState`): the state rate for the line's good (`goods`; a good not listed is not taxed), plus the
  statewide uniform local rate (`localUniformE8`, booked at local level) on goods taxed by the state. The tax is inside
  the amount (`amount x r / (1 + r)`), or `taxExclusivePrice x r` when the line gives that key. Borne by the household.
* **motor vehicle sales / use / excise tax on a purchase (5112)**: each `purchases` entry of kind `vehicle` in the state:
  `min(price x rate, cap) + flat`.
* **annual vehicle tax (5200)**: each `assets` entry of kind `vehicle` in the state (its `region`, else `usState`):
  `flat + value x share(vehicleAge) x rate`, `share` from `vehAnnualAge` (basis points of value by age 0, 1, 2, ...;
  the last entry for older vehicles; none = 100 %).
* **real-estate transfer tax (4400)** on a `purchases` entry (buyer) or `disposals` entry (seller) of kind `home`,
  `realEstate` or `land` whose `region` is the state code (no fallback to `usState`), by the side the statute makes liable (`deedPayer`): per unit (`deedUnitRate` micro-dollars per
  `deedUnit` dollars of consideration or part of it) or by brackets of the consideration (marginal, or the bracket's rate
  on the whole when `deedWhole`); a **mortgage recording tax** on a purchase's `mortgage` amount.
* **use tax** (5112, `useTax`): a consumption line bought in another state (`region` a different state code) by a
  household of the state: the home rate for the good on the price less the tax paid there (`salesTaxPaid`, else the other
  state's tax as this table computes it, else 0 where that state has no sales tax; unknown: not charged); services used
  where bought (meals, lodging, utilities, ...) and lines marked `usedOutOfState` are left out. **Vehicles** (`useVehicle`):
  a vehicle bought in another state with no tax paid there (a state without a sales tax, or `salesTaxPaid: 0`) bears the
  home state's vehicle tax.
Records carrying a key of an existing keyed rule (`salesTaxState`, `salesTaxCity`, `hotelCity`, or any key starting
`us` followed by the state code, e.g. `usNj...`) or a state's `deferKeys` are left to that rule. Whole dollars, half up.
-/

namespace UsGlobal.SalesEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

structure GoodRate where
  /-- L057 D5: the kernel good (was its name as a String, matched with `Good.name`) -/
  good : Good
  /-- the line sub-category the rate is for (`none`: the good's own rate); display and selection only by `subRates` -/
  subCategory : Option String := none
  rateE8 : Int := 0
  deriving Inhabited

structure Bracket where
  upTo : Int := 0
  rateE8 : Int := 0
  deriving Inhabited

/-- Who pays the deed/realty transfer tax: none given (`""`), the `buyer`, the `seller`. L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive DeedPayer where
  | none_ | buyer | seller
  deriving Repr, BEq, DecidableEq, Inhabited

def DeedPayer.name : DeedPayer → String
  | .none_ => ""
  | .buyer => "buyer"
  | .seller => "seller"

instance : ToString DeedPayer := ⟨DeedPayer.name⟩

structure SalesParams where
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
  stateName : String
  goods : List GoodRate := []
  localUniformE8 : Int := 0
  salesCite : String := ""
  vehE8 : Int := 0
  vehMax : Int := 0
  vehFlat : Int := 0
  vehCite : String := ""
  vehAnnualE8 : Int := 0
  vehAnnualAge : List Int := []
  vehAnnualFlat : Int := 0
  vehAnnualCite : String := ""
  deedPayer : DeedPayer := .none_
  deedUnit : Int := 0
  deedUnitRate : Int := 0
  deedBrackets : List Bracket := []
  deedWhole : Bool := false
  deedCite : String := ""
  mortE8 : Int := 0
  mortCite : String := ""
  /-- use tax on goods a resident buys in another state for use here, less the other state's tax paid -/
  useTax : Bool := false
  useCite : String := ""
  /-- the state's vehicle tax on a vehicle a resident buys in another state (registered here), no credit -/
  useVehicle : Bool := false
  useVehCite : String := ""
  deferKeys : List String := []
  cites : String := ""
  notModelled : List String := []
  deriving Inhabited

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def keysOf (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

def isStateCode (s : String) : Bool := s.length == 2 && s.all Char.isUpper

def recState (h j : Json) : String :=
  let r := TaxKernel.K.«region».str j
  if isStateCode r then r else TaxKernel.K.«usState».str h

/-- Real estate needs its own state code (`region`): a record without one is the model's Los Angeles default
(UsGlobal/Transfers.lean). -/
def realtyState (h j : Json) : String :=
  let r := TaxKernel.K.«region».str j
  let s := TaxKernel.K.«usState».str h
  -- model review, 2 Dec 2026 (CALC-US-1): without a region the realty lies in the state the household states (not California)
  if isStateCode r then r else if r == "" && isStateCode s && s != "CA" then s else ""

/-- A record left to an existing keyed rule. -/
def deferred (p : SalesParams) (h j : Json) : Bool :=
  let pre := "us" ++ (p.state.code.take 1).toString ++ ((p.state.code.drop 1).toString.toLower)
  (["salesTaxState", "salesTaxCity", "hotelCity"] : List String).any (hasKey j ·)
    || (keysOf j).any (fun k => k.startsWith pre)
    || p.deferKeys.any (fun k => hasKey j k || hasKey h k)

def lookup (table : List (String × SalesParams)) (st : String) : Option SalesParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def e8 (x r : Int) : Int := divR .halfUp (pos x * r) 100000000

def stmt (p : SalesParams) (cite detail : String) : String :=
  s!"{cite}; tax year 2026; parameter engine SalesEngine26: {p.state} {detail}"

/-- Tab vatclass (1 Dec 2026): (state, good, sub-category, rate x 1e-8) where a state's statute taxes a line's
sub-category apart from its good. Illinois: food for human consumption off the premises is 0 % state from 1 January 2026
(35 ILCS 120/2-10), but candy, soft drinks and alcoholic beverages are not such food and pay the general 6.25 %; candy
is a sweet "not containing flour" (86 Ill. Adm. Code 130.310). A line `food` with sub-category `"candy"` pays 6.25 % in
Illinois; elsewhere, and without a sub-category, the state's rate for the good applies as before. -/
def subRates : List (UsState × Good × UsGlobal.UsSub × Int) := [(.IL, .food, .«candy», 6250000)]

def goodRate (p : SalesParams) (s : Spend) (j : Json) : Option GoodRate :=
  match subRates.find? (fun (st, gd, sb, _) => st == p.state && gd == s.good && sb == UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j)) with
  | some (_, _, sb, r) => some { good := s.good, subCategory := some sb.text, rateE8 := r }
  | none => p.goods.find? (·.good == s.good)

def salesLine (p : SalesParams) (s : Spend) (j : Json) (i : Nat) : List Charge :=
  match goodRate p s j with
  | none => []
  | some gr =>
    if gr.rateE8 <= 0 then [] else
    let loc := p.localUniformE8
    let total := gr.rateE8 + loc
    let excl := TaxKernel.K.«taxExclusivePrice».has j
    let base := if excl then pos (TaxKernel.K.«taxExclusivePrice».int j) else pos s.amount
    let part := fun (r : Int) => if excl then e8 base r else divR .halfUp (base * r) (100000000 + total)
    [charge .salesTax s!"{p.stateName} sales and use tax" base id (fun _ => part gr.rateE8)
      (event := s!"line {i+1}") (level := .state) (bearer := .consumer)
      (statute := stmt p p.salesCite s!"{gr.good.name}{match gr.subCategory with | some sb => "/" ++ sb | none => ""} at {gr.rateE8} x 1e-8 on {if excl then "the tax-exclusive price" else "the amount with the tax inside"} {base}{if gr.subCategory.isSome then " (line sub-category; 35 ILCS 120/2-10, 86 Ill. Adm. Code 130.310)" else ""}")] ++
    (if loc <= 0 then [] else
      [charge .salesTax s!"{p.stateName} statewide uniform local sales tax" base id (fun _ => part loc)
        (event := s!"line {i+1}") (level := .local) (bearer := .consumer)
        (statute := stmt p p.salesCite s!"statewide uniform local rate {loc} x 1e-8 on {base}")])

def tierTax (bs : List Bracket) (whole : Bool) (x : Int) : Int :=
  if whole then
    match bs.find? (fun b => b.upTo <= 0 || x <= b.upTo) with
    | some b => e8 x b.rateE8
    | none => 0
  else
    divR .halfUp ((bs.foldl (fun (acc : Int × Int) b =>
      let hi := if b.upTo <= 0 then x else min x b.upTo
      (acc.1 + pos (hi - acc.2) * b.rateE8, if b.upTo <= 0 then x else max acc.2 b.upTo)) (0, 0)).1) 100000000

def deedTax (p : SalesParams) (x : Int) : Int :=
  if p.deedUnit > 0 then divR .halfUp (((pos x + p.deedUnit - 1) / p.deedUnit) * p.deedUnitRate) 1000000
  else tierTax p.deedBrackets p.deedWhole (pos x)

def isRealty (k : String) : Bool := k == "home" || k == "realEstate" || k == "land"

/-- States with no state sales tax: nothing is paid there, so the credit against the use tax is 0. -/
def noSalesTax : List String := ["AK", "DE", "MT", "NH", "OR"]

/-- Services and supplies used where bought (meals, lodging, utilities, ...): no use tax at home. -/
def useExempt (gd : Good) : Bool :=
  match gd with
  | .restaurants | .hotels | .transport | .financial | .insurance | .rent | .water | .electricity | .gas
  | .education | .health | .communication => true
  | _ => false

/-- The home state's use tax on consumption lines bought in another state (`region` a different state code):
the home state's rate for the good on the price, less the tax paid to the other state (`salesTaxPaid`, else that state's
tax as this table computes it, else 0 in a state without a sales tax; when the tax paid is unknown, nothing is charged). -/
def useLines (table : List (String × SalesParams)) (g : CanonGlobal) (lookupF : String → Option SalesParams) : List Charge :=
  let h := g.household.raw
  let hst := TaxKernel.K.«usState».str h
  let cs := arr (g.raw.getObjValD TaxKernel.K.«consumption».name)
  if cs.length != g.consumption.length then [] else
  match lookupF hst with
  | none => []
  | some ph =>
    if !ph.useTax then [] else
    ((g.consumption.zip cs).zipIdx).flatMap fun ((s, j), i) =>
      let r := TaxKernel.K.«region».str j
      if !isStateCode r || r == hst || useExempt s.good || TaxKernel.K.«usedOutOfState».bool j || deferred ph h j then [] else
      match ph.goods.find? (·.good == s.good) with
      | none => []
      | some gr =>
        if gr.rateE8 <= 0 then [] else
        let paid? : Option Int :=
          if TaxKernel.K.«salesTaxPaid».has j then some (pos (TaxKernel.K.«salesTaxPaid».int j))
          else match lookupF r with
            | some pr => some (isum ((salesLine pr s j i).map (·.due)))
            | none => if noSalesTax.contains r then some 0 else none
        match paid? with
        | none => []
        | some paid =>
          let base := if TaxKernel.K.«taxExclusivePrice».has j then pos (TaxKernel.K.«taxExclusivePrice».int j) else pos (s.amount - paid)
          let t := e8 base gr.rateE8
          if t - paid <= 0 then [] else
          [charge .salesTax s!"{ph.stateName} use tax" base id (fun _ => t - paid)
            (event := s!"line {i+1}") (level := .state)
            (statute := stmt ph ph.useCite s!"{s.good.name} bought in {r}: {gr.rateE8} x 1e-8 on {base} = {t}, less tax paid there {paid}")]

-- tab vatclass: Illinois candy at 6.25 %, food without a sub-category unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (subRates.find? (fun (st, gd, sb, _) => st == UsState.IL && gd == Good.food && sb.text == "candy")).map (·.2.2.2) == some 6250000
#guard (subRates.find? (fun (st, gd, sb, _) => st == UsState.IL && gd == Good.food && sb.text == "")).isNone

def engineCharges (table : List (String × SalesParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let cs := arr (g.raw.getObjValD TaxKernel.K.«consumption».name)
  let sales := if cs.length != g.consumption.length then [] else
    ((g.consumption.zip cs).zipIdx).flatMap fun ((s, j), i) =>
      match lookup table (recState h j) with
      | none => []
      | some p => if deferred p h j then [] else salesLine p s j i
  let hst := TaxKernel.K.«usState».str h
  let useVeh := (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j, i) =>
    let r := TaxKernel.K.«region».str j
    if TaxKernel.K.«kind».str j != "vehicle" || !isStateCode r || r == hst then [] else
    match lookup table hst with
    | none => []
    | some ph =>
      if !ph.useVehicle || deferred ph h j || (ph.vehE8 <= 0 && ph.vehFlat <= 0) then [] else
      -- no credit for tax paid elsewhere is applied, so the tax is charged only where none was paid there
      if !(noSalesTax.contains r || (TaxKernel.K.«salesTaxPaid».has j && TaxKernel.K.«salesTaxPaid».int j == 0)) then [] else
      let price := pos (TaxKernel.K.«price».int j)
      let t := e8 price ph.vehE8
      let t := (if ph.vehMax > 0 then min t ph.vehMax else t) + ph.vehFlat
      [charge .salesTax s!"{ph.stateName} motor vehicle tax (vehicle bought in {r})" price id (fun _ => t)
        (event := s!"purchase {i+1}") (level := .state)
        (statute := stmt ph ph.useVehCite s!"vehicle bought in {r} for registration here, price {price} at {ph.vehE8} x 1e-8, no tax paid there")]
  let buys := (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j, i) =>
    let k := TaxKernel.K.«kind».str j
    match lookup table (if isRealty k then realtyState h j else recState h j) with
    | none => []
    | some p =>
      if deferred p h j then [] else
      let price := pos (TaxKernel.K.«price».int j)
      (if k == "vehicle" && (p.vehE8 > 0 || p.vehFlat > 0) then
        let t := e8 price p.vehE8
        let t := (if p.vehMax > 0 then min t p.vehMax else t) + p.vehFlat
        [charge .salesTax s!"{p.stateName} motor vehicle sales and use tax" price id (fun _ => t)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := stmt p p.vehCite s!"vehicle price {price} at {p.vehE8} x 1e-8{if p.vehMax > 0 then s!", at most {p.vehMax}" else ""}{if p.vehFlat > 0 then s!", plus {p.vehFlat}" else ""}")]
      else []) ++
      (if isRealty k && p.deedPayer == .buyer && (p.deedUnit > 0 || !p.deedBrackets.isEmpty) then
        [charge .transactions s!"{p.stateName} real estate transfer tax" price id (fun x => deedTax p x)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := stmt p p.deedCite s!"consideration {price}, paid by the buyer")]
      else []) ++
      (if isRealty k && p.mortE8 > 0 && TaxKernel.K.«mortgage».has j then
        let m := pos (TaxKernel.K.«mortgage».int j)
        [charge .transactions s!"{p.stateName} mortgage recording tax" m id (fun x => e8 x p.mortE8)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := stmt p p.mortCite s!"mortgage {m} at {p.mortE8} x 1e-8")]
      else [])
  let sells := (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).zipIdx.flatMap fun (j, i) =>
    match lookup table (realtyState h j) with
    | none => []
    | some p =>
      if deferred p h j || !isRealty (TaxKernel.K.«kind».str j) || p.deedPayer != .seller
        || (p.deedUnit <= 0 && p.deedBrackets.isEmpty) then [] else
      let x := pos (TaxKernel.K.«proceeds».int j)
      [charge .transactions s!"{p.stateName} real estate transfer tax" x id (fun y => deedTax p y)
        (event := s!"disposal {i+1}") (onDisposal := true) (level := .state)
        (statute := stmt p p.deedCite s!"consideration {x}, paid by the seller")]
  let annual := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j, i) =>
    if TaxKernel.K.«kind».str j != "vehicle" then [] else
    match lookup table (recState h j) with
    | none => []
    | some p =>
      if deferred p h j || (p.vehAnnualE8 <= 0 && p.vehAnnualFlat <= 0) then [] else
      let v := pos (TaxKernel.K.«value».int j)
      let age := (TaxKernel.K.«vehicleAge».nat j)
      let share : Int := if p.vehAnnualAge.isEmpty then 10000 else
        (p.vehAnnualAge.drop (min age (p.vehAnnualAge.length - 1))).headD 10000
      let t := p.vehAnnualFlat + divR .halfUp (v * share * p.vehAnnualE8) (10000 * 100000000)
      [charge .useOfGoods s!"{p.stateName} annual motor vehicle tax" v id (fun _ => t)
        (event := s!"asset {i+1}") (level := .state)
        (statute := stmt p p.vehAnnualCite s!"value {v}, age {age}, {share} bp of value at {p.vehAnnualE8} x 1e-8, plus {p.vehAnnualFlat}")]
  sales ++ useLines table g (lookup table) ++ buys ++ useVeh ++ sells ++ annual

def engineNotes (table : List (String × SalesParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let recs := arr (g.raw.getObjValD TaxKernel.K.«consumption».name) ++ arr (g.raw.getObjValD TaxKernel.K.«purchases».name) ++ arr (g.raw.getObjValD TaxKernel.K.«disposals».name)
    ++ arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  let ps := recs.filterMap fun j => lookup table (recState h j)
  let uniq := ps.foldl (fun acc p => if acc.any (·.state == p.state) then acc else acc ++ [p]) []
  uniq.map fun p =>
    s!"5112 grade C: {p.stateName} 2026 sales and use, vehicle and real-estate transfer taxes by the parameter engine (UsGlobal/SalesEngine26.lean): state rate (and any statewide uniform local rate) only, county and city rates not modelled; the tax is taken as inside each consumption amount unless taxExclusivePrice is given" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.SalesEngine26
