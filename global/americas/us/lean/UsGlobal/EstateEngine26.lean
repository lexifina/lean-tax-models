import UsGlobal.Pit

/-!
# United States: 2026 state estate and inheritance taxes, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices each `transfers` entry of kind `inheritance` from one `EstateParams` record per state
(schema `uscov/nonincome/estate/SCHEMA.md`; records generated into `UsGlobal/EstateParams26.lean`; a state is
in the table only when its worked cases match on a kept build). The state is the transfer's `region` (the decedent's
state of domicile; a two-letter code), else the household `usState`. Deaths in 2026.

* **Estate tax** (on the decedent's estate, booked on the recipient's line as the model's New York rule does): the
  estate is the transfer's `taxableEstate` when given, else its `value` (a transfer to a spouse or a charity without
  `taxableEstate` is taken as fully deducted: no tax). `estateMode`:
  `excess`: brackets on (estate - exclusion); `credit`: brackets on the estate less brackets on the exclusion amount;
  `whole`: brackets on the whole estate, nothing when the estate is at most the exclusion.
* **Inheritance tax** (on what this recipient receives, `value`): the recipient's class by `relation` (spouse, child,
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

structure EstateParams where
  state : String
  stateName : String
  estateMode : String := ""          -- "" = no estate tax | excess | credit | whole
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
  if p.estateMode == "excess" then bandsTax p.estateBands (pos (e - p.exclusion))
  else if p.estateMode == "credit" then
    pos (divR .halfUp (bandsE8 p.estateBands e - bandsE8 p.estateBands (min e p.exclusion)) 100000000)
  else if p.estateMode == "whole" then (if e <= p.exclusion then 0 else bandsTax p.estateBands e)
  else 0

def inhTax (c : InhClass) (v : Int) : Int :=
  let x := pos (v - c.exempt)
  if x <= 0 then 0
  else if c.whole then divR .halfUp (pos v * ((c.bands.head?.map (·.rateE8)).getD 0)) 100000000
  else bandsTax c.bands x

def deferred (p : EstateParams) (h j : Json) : Bool :=
  let pre := "us" ++ (p.state.take 1).toString ++ ((p.state.drop 1).toString.toLower)
  (["maTaxableEstate", "nyTaxableEstate"] : List String).any (hasKey j ·)
    || (keysOf j).any (fun k => k.startsWith pre)
    || p.deferKeys.any (fun k => hasKey j k || hasKey h k)

def stmt (p : EstateParams) (cite detail : String) : String :=
  s!"{cite}; deaths in 2026; parameter engine EstateEngine26: {p.state} {detail}"

def engineCharges (table : List (String × EstateParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  (arr (g.raw.getObjValD "transfers")).zipIdx.flatMap fun (j, i) =>
    if strField j "kind" == "gift" then [] else
    let r := strField j "region"
    let st := if isStateCode r then r else strField h "usState"
    match lookup table st with
    | none => []
    | some p =>
      if deferred p h j then [] else
      let rel := strField j "relation" "unrelated"
      let v := pos (intField j "value")
      let est : Int := if hasKey j "taxableEstate" then pos (intField j "taxableEstate")
        else if rel == "spouse" || rel == "charity" then 0 else v
      (if p.estateMode == "" then [] else
        [charge .estate s!"{p.stateName} estate tax" est id (fun x => estateTax p x)
          (event := s!"transfer {i+1}") (level := .state)
          (statute := stmt p p.estateCite s!"estate {est} ({if hasKey j "taxableEstate" then "taxableEstate given" else "the transfer's value"}), exclusion {p.exclusion}, mode {p.estateMode}")]) ++
      (match p.classes.find? (fun c => c.relations.contains rel) with
       | none => []
       | some c =>
         [charge .estate s!"{p.stateName} inheritance tax" v id (fun x => inhTax c x)
           (event := s!"transfer {i+1}") (level := .state)
           (statute := stmt p p.inhCite s!"recipient {rel}: class {c.name}, exemption {c.exempt}, value {v}")])

def engineNotes (table : List (String × EstateParams)) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let ps := (arr (g.raw.getObjValD "transfers")).filterMap fun j =>
    if strField j "kind" == "gift" then none else
    let r := strField j "region"
    lookup table (if isStateCode r then r else strField h "usState")
  let uniq := ps.foldl (fun acc p => if acc.any (·.state == p.state) then acc else acc ++ [p]) []
  uniq.map fun p =>
    s!"4300 incomplete: {p.stateName} 2026 estate / inheritance tax by the parameter engine (UsGlobal/EstateEngine26.lean): the estate tax is on the transfer's taxableEstate (else its value, a spouse or charity transfer taken as deducted) and booked on the recipient's line; deductions, credits for other states' taxes and lifetime gifts not modelled unless inside taxableEstate" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.EstateEngine26
