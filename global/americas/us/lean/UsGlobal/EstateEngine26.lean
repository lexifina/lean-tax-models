import UsGlobal.UsState
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States: 2026 state estate and inheritance taxes, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices each `transfers` entry of kind `inheritance` from one `EstateParams` record per state
(schema `uscov/nonincome/estate/SCHEMA.md`; records generated into `UsGlobal/EstateParams26.lean`; a state is
in the table only when its worked cases match on a kept build). The state is the transfer's `region` (the decedent's
state of domicile; a two-letter code), else the household `usState`. Deaths in 2026.

* **Estate tax** (on the decedent's estate, booked on the recipient's line as the model's New York rule does), computed
  ONCE per estate: the records of one state with the same `estateId` (none = one estate per state); the estate is the
  largest `taxableEstate` the records give, else the sum of their values less the shares passing to a spouse or a charity. `estateMode`:
  `excess`: brackets on (estate - exclusion); `credit`: brackets on the estate less brackets on the exclusion amount;
  `whole`: brackets on the whole estate, nothing when the estate is at most the exclusion.
* **Inheritance tax** (once per beneficiary of the estate: records with the same `person` and `relation`, values summed): the recipient's class by `relation` (spouse, child,
  grandchild, parent, sibling, nieceNephew, otherRelative, unrelated, charity), then the class exemption and its
  marginal brackets on the excess (`classWhole`: the class's first bracket rate on the whole value once above the
  exemption).
Transfers carrying a key of an existing keyed rule (`maTaxableEstate`, `nyTaxableEstate`, a key starting `us` + the
state code) or a state's `deferKeys` are left to that rule. Whole dollars, half up.
-/

namespace UsGlobal.EstateEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- (upper bound of the slice, 0 = none; rate as a fraction x 10^8) -/
structure Band where
  upTo : Int := 0
  rateE8 : Int := 0
  deriving Inhabited

structure InhClass where
  name : String
  relations : List String := []
  exempt : Int := 0
  bands : List Band := []
  whole : Bool := false
  deriving Inhabited

/-- The estate tax method: none (`""`, no estate tax), bands on the `excess` over the exclusion, a `credit` against the tax on the whole, or the `whole` estate once above the exclusion. L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive EstateMode where
  | none_ | excess | credit | whole
  deriving Repr, BEq, DecidableEq, Inhabited

def EstateMode.name : EstateMode → String
  | .none_ => ""
  | .excess => "excess"
  | .credit => "credit"
  | .whole => "whole"

instance : ToString EstateMode := ⟨EstateMode.name⟩

structure EstateParams where
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
  stateName : String
  estateMode : EstateMode := .none_
  exclusion : Int := 0
  estateBands : List Band := []
  estateCite : String := ""
  classes : List InhClass := []
  inhCite : String := ""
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

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def lookup (table : List (String × EstateParams)) (st : String) : Option EstateParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

/-- Marginal tax in 10^-8 dollars on `x`. -/
def bandsE8 (bs : List Band) (x : Int) : Int :=
  (bs.foldl (fun (acc : Int × Int) b =>
    let hi := if b.upTo <= 0 then pos x else min (pos x) b.upTo
    (acc.1 + pos (hi - acc.2) * b.rateE8, if b.upTo <= 0 then max acc.2 (pos x) else max acc.2 b.upTo)) (0, 0)).1

def bandsTax (bs : List Band) (x : Int) : Int := divR .halfUp (bandsE8 bs x) 100000000

def estateTax (p : EstateParams) (e : Int) : Int :=
  if p.estateMode == .excess then bandsTax p.estateBands (pos (e - p.exclusion))
  else if p.estateMode == .credit then
    pos (divR .halfUp (bandsE8 p.estateBands e - bandsE8 p.estateBands (min e p.exclusion)) 100000000)
  else if p.estateMode == .whole then (if e <= p.exclusion then 0 else bandsTax p.estateBands e)
  else 0

def inhTax (c : InhClass) (v : Int) : Int :=
  let x := pos (v - c.exempt)
  if x <= 0 then 0
  else if c.whole then divR .halfUp (pos v * ((c.bands.head?.map (·.rateE8)).getD 0)) 100000000
  else bandsTax c.bands x

def deferred (p : EstateParams) (h j : Json) : Bool :=
  let pre := "us" ++ (p.state.code.take 1).toString ++ ((p.state.code.drop 1).toString.toLower)
  (["maTaxableEstate", "nyTaxableEstate"] : List String).any (hasKey j ·)
    || (keysOf j).any (fun k => k.startsWith pre)
    || p.deferKeys.any (fun k => hasKey j k || hasKey h k)

def stmt (p : EstateParams) (cite detail : String) : String :=
  s!"{cite}; deaths in 2026; parameter engine EstateEngine26: {p.state} {detail}"

/-- One inheritance record: (state, its params, estate key, the record). -/
def recOf (table : List (String × EstateParams)) (h j : Json) : Option (String × EstateParams × String × Json) :=
  if TaxKernel.K.«kind».str j == "gift" then none else
  let r := TaxKernel.K.«region».str j
  let st := if isStateCode r then r else TaxKernel.K.«usState».str h
  match lookup table st with
  | none => none
  | some p => if deferred p h j then none else some (st, p, TaxKernel.K.«estateId».str j, j)

def dedupe (xs : List String) : List String := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Estate tax once per estate (records of one state with the same `estateId`, none = one estate per state): on the
largest `taxableEstate` the records give, else the sum of the values of the records not passing to a spouse or a charity.
Inheritance tax once per beneficiary of that estate (same `person` and `relation`), on the sum of their values. -/
def engineCharges (table : List (String × EstateParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let recs := (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).filterMap (recOf table h)
  let keys := dedupe (recs.map (fun (st, _, e, _) => st ++ "|" ++ e))
  keys.flatMap fun key =>
    let grp := recs.filter (fun (st, _, e, _) => st ++ "|" ++ e == key)
    match grp.head? with
    | none => []
    | some (_, p, eid, _) =>
      let js := grp.map (fun (_, _, _, j) => j)
      let given := js.filter (hasKey · "taxableEstate")
      let est : Int :=
        if !given.isEmpty then given.foldl (fun m j => max m (pos (TaxKernel.K.«taxableEstate».int j))) 0
        else isum (js.map fun j =>
          let rel := TaxKernel.K.«relation».str j "unrelated"
          if rel == "spouse" || rel == "charity" then 0 else pos (TaxKernel.K.«value».int j))
      let label := if eid == "" then "" else s!" {eid}"
      (if p.estateMode == .none_ then [] else
        [charge .estate s!"{p.stateName} estate tax" est id (fun x => estateTax p x)
          (event := s!"estate{label} ({p.state})") (level := .state)
          (statute := stmt p p.estateCite s!"estate {est} ({if given.isEmpty then s!"sum of {js.length} transfer value(s), spouse and charity shares deducted" else "taxableEstate given"}), exclusion {p.exclusion}, mode {p.estateMode}; computed once for the estate")]) ++
      (let bens := dedupe (js.map fun j => toString (TaxKernel.K.«person».int j) ++ "|" ++ TaxKernel.K.«relation».str j "unrelated")
       bens.flatMap fun b =>
         let mine := js.filter (fun j => toString (TaxKernel.K.«person».int j) ++ "|" ++ TaxKernel.K.«relation».str j "unrelated" == b)
         let rel := (mine.head?.map (fun j => TaxKernel.K.«relation».str j "unrelated")).getD "unrelated"
         let v := isum (mine.map (fun j => pos (TaxKernel.K.«value».int j)))
         match p.classes.find? (fun c => c.relations.contains rel) with
         | none => []
         | some c =>
           [charge .estate s!"{p.stateName} inheritance tax" v id (fun x => inhTax c x)
             (event := s!"inheritance{label} ({p.state}, {rel})") (level := .state)
             (statute := stmt p p.inhCite s!"recipient {rel}: class {c.name}, exemption {c.exempt}, share {v} from {mine.length} transfer(s)")])

def engineNotes (table : List (String × EstateParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let ps := (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).filterMap fun j =>
    if TaxKernel.K.«kind».str j == "gift" then none else
    let r := TaxKernel.K.«region».str j
    lookup table (if isStateCode r then r else TaxKernel.K.«usState».str h)
  let uniq := ps.foldl (fun acc p => if acc.any (·.state == p.state) then acc else acc ++ [p]) []
  uniq.map fun p =>
    s!"4300 grade C: {p.stateName} 2026 estate / inheritance tax by the parameter engine (UsGlobal/EstateEngine26.lean): the estate tax is computed once per estate (records of one state with the same estateId) on the largest taxableEstate given, else on the sum of the records' values less spouse and charity shares, and booked on the recipient's line; inheritance tax once per beneficiary; deductions, credits for other states' taxes and lifetime gifts not modelled unless inside taxableEstate" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.EstateEngine26
