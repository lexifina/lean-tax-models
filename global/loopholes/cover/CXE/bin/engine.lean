/-! ## Concept engine (shared statutory concepts on a company line; generated, the same text in every model)

Every concept key is optional. A line that gives none of them runs the released families unchanged (`wrapF_off`,
`extra_off`, `adj_off`), so its output is byte-identical. When a key is given, the company record is adjusted by the
statute's rule (a deduction or exemption is added to `exemptIncome`, an inclusion to `addBacks`; in models that read
only `profit`, to `profit`), and amounts the statute computes on another base (a credit, a turnover-based regime, a
tax on loans to shareholders) are booked by one extra family. Where the model already implements the statute under an
older key, the concept key is passed to that key (`alias`). -/

def cKeys : List String :=
  ["participationHeldDays", "participationCost", "shareGain", "ipRegimeIncome", "ipNexusBp", "shippingProfit",
   "netTonnage", "groupLossClaimed", "groupStakeBp", "groupLossSource", "incentiveYear", "rdSpend", "ringFencedLoss",
   "turnoverRegime", "distributedBp", "patronageRefunds", "shareholderLoans", "shareholderLoanRateBp",
   "charitableDonations", "qualifyingEquity", "associatedCompanies", "acquiredIntangiblesCost", "foreignSourceProfit", "liquidationGain"]

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def bpOf (x r : Int) : Int := divR .down (x * r) 10000
def coJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def active (g : CanonGlobal) : Bool := g.entity == .company && cKeys.any (has (coJ g))

/-- participation exemption on dividends or gains on shares: tiers (min stake bp, or min cost of the holding (-1:
none), min days held, share exempt bp); the best tier met applies -/
structure Part where
  tiers : List (Int × Int × Int × Int)
  /-- tiers for shares admitted to trading on a regulated market (`participationListed` true) and for other shares
  (`participationListed` false); empty: `tiers`. Without `participationListed`, `tiers` applies. -/
  listedTiers : List (Int × Int × Int × Int) := []
  unlistedTiers : List (Int × Int × Int × Int) := []
  statute : String
  /-- dividends from a company resident elsewhere: the relief needs a tax rate on profits in the payer's country of
  at least this (`dividendSourceTaxRateBp`; 0 or absent: not given, the condition reads as met) -/
  minSourceRateBp : Int := 0
  /-- enum facts that can establish an alternative treaty route when the stated foreign source rate is below the threshold -/
  sourceRateOverrideValues : List (String × List String) := []
  /-- no relief for the part of the dividends that the payer deducted (`dividendsDeductibleAtSource`) -/
  antiHybrid : Bool := false
  /-- no relief for shares in a company whose assets are mainly immovable property (`participationPropertyRich`) -/
  noPropertyRich : Bool := false
  /-- dividends from a company resident elsewhere are charged only for a company with this status (a boolean
  company key); for other companies they are outside the charge. Empty: every company -/
  onlyFlag : String := ""
  /-- Any resolved denial fact blocks the relief for this homogeneous income bucket. -/
  denyFlags : List String := []
  /-- Each required enum fact must be supplied and belong to its permitted values. -/
  requiredValues : List (String × List String) := []
/-- IP regime: share of the qualifying income (times the nexus fraction) taken out of the base, by tiers of income -/
structure Ip where
  tiers : List (Int × Int)
  nexus : Bool := true
  statute : String
/-- tonnage: deemed profit a day by tonnage bands (upper bound or -1, rate in 1/100 currency unit per `perTons`) -/
structure Ton where
  bands : List (Int × Int) := []
  perTons : Int := 100
  exemptBp : Int := 10000
  statute : String
/-- group loss relief: a group member's loss of the year set against this company's profit -/
structure Grp where
  minStakeBp : Int
  lossShareBp : Int := 10000
  /-- cap on foreign group loss as a share of the domestic group income represented by profit; -1: none -/
  foreignCapProfitBp : Int := -1
  statute : String
/-- statutory tax holiday: (first year, last year, share of the profit exempt) -/
structure Hol where
  sched : List (Int × Int × Int)
  statute : String
/-- R&D: additional deduction by tiers (upper bound or -1, bp; negative bp = taxable credit) and/or a credit -/
structure Rd where
  extra : List (Int × Int) := []
  creditBp : Int := 0
  creditBaseCap : Int := -1
  creditCap : Int := -1
  refundable : Bool := false
  tax : String := "R&D credit"
  statute : String
structure Ring where
  statute : String
/-- turnover-based regime replacing the profit tax: tax by turnover tiers (upper bound or -1, bp) -/
structure Turn where
  maxTurnover : Int
  minTurnover : Int := 0
  bands : List (Int × Int)
  maxEmployees : Int := -1
  tax : String
  statute : String
/-- property investment company regime: exempt (or distributions deducted) when it distributes enough -/
structure Reit where
  minDistBp : Int
  exempt : Bool := true
  /-- the regime is not available when the company holds immovable property located in the country
  (`domesticPropertyHeld` above 0) -/
  noDomesticProperty : Bool := false
  statute : String
structure Coop where
  statute : String
/-- loans to individual shareholders: deemed interest and/or a tax on the loan -/
structure Loan where
  deemedRateBp : Int := -1
  chargeBp : Int := 0
  tax : String := ""
  statute : String
/-- donations to qualifying charities (expensed in `profit`): deduction caps on the income before them, on turnover
(plus payroll when `withPayroll`) or absolute (`either`: the highest cap given, else the lowest); an additional
deduction; or not deductible and a credit with its own caps -/
structure Don where
  deductible : Bool := true
  capProfitBp : Int := -1
  capTurnoverBp : Int := -1
  withPayroll : Bool := false
  capAbs : Int := -1
  either : Bool := false
  extraBp : Int := 0
  creditBp : Int := 0
  creditBaseCapProfitBp : Int := -1
  creditCapTurnoverBp : Int := -1
  creditCapAbs : Int := -1
  creditCapTaxBp : Int := -1
  creditEither : Bool := true
  /-- deduction only for donations above this share of the income before them (-1: none) -/
  floorProfitBp : Int := -1
  /-- credit by tiers of the donations retained (upper bound or -1, bp); empty: `creditBp` on all -/
  creditTiers : List (Int × Int) := []
  /-- donations retained for the credit: at most this share of turnover or this amount, the higher (-1: none) -/
  creditBaseCapTurnoverBp : Int := -1
  creditBaseCapAbs : Int := -1
  tax : String := "credit for donations"
  statute : String
/-- notional interest deduction: `rateBp` of the qualifying equity (`qualifyingEquity`), at most `capProfitBp` of the
income before it and `capAbs` -/
structure Nid where
  rateBp : Int
  capProfitBp : Int := -1
  capAbs : Int := -1
  statute : String
/-- purchased goodwill and similar intangibles: `num`/`den` of the cost (`acquiredIntangiblesCost`) is deducted each
year, at most `capProfitBp` of the income before it -/
structure Amort where
  num : Int := 1
  den : Int
  capProfitBp : Int := -1
  statute : String
/-- a statute that charges only income arising in (or received in) the country: `exemptBp` of the profit from a
source outside it and not received in it (`foreignSourceProfit`, included in `profit`) is outside the charge -/
structure Terr where
  exemptBp : Int := 10000
  statute : String
/-- profit bands whose limits are shared with associated companies: marginal rates by bands (upper bound or -1, bp);
with n associated companies (`associatedCompanies`) each limit is divided by n + 1, and the difference is booked -/
structure Shared where
  bands : List (Int × Int)
  tax : String := "profit limits shared with associated companies"
  statute : String

structure P where
  byProfit : Bool := false
  alias : List (String × String) := []
  flagAlias : List (String × String) := []
  div : Option Part := none
  gain : Option Part := none
  ip : Option Ip := none
  ton : Option Ton := none
  grp : Option Grp := none
  hol : Option Hol := none
  rd : Option Rd := none
  ring : Option Ring := none
  turn : Option Turn := none
  reit : Option Reit := none
  coop : Option Coop := none
  loan : Option Loan := none
  don : Option Don := none
  nid : Option Nid := none
  assoc : Option Shared := none
  amort : Option Amort := none
  terr : Option Terr := none
  /-- dividends from companies resident elsewhere (`foreignDividendsReceived`, part of `dividendsReceived`); when
  given, `div` covers only the dividends from resident companies -/
  fdiv : Option Part := none
  /-- gain on the liquidation of a company in which the shares are held (`liquidationGain`, included in `profit`) -/
  liq : Option Part := none
  /-- the statute relieves dividends between companies and the model itself does not: `div` (and `fdiv`) apply to
  every company line with `dividendsReceived`, also without the holding facts -/
  divAlways : Bool := false

/-- the layer acts on a company line that gives a concept key or, with `divAlways`, has dividends received -/
def actsOn (p : P) (g : CanonGlobal) : Bool :=
  active g || (p.divAlways && g.entity == .company && num (coJ g) "dividendsReceived" != 0)

def tiersFor (r : Part) (co : Json) : List (Int × Int × Int × Int) :=
  if has co "participationListed" then
    (if boolField co "participationListed" then (if r.listedTiers.isEmpty then r.tiers else r.listedTiers)
     else (if r.unlistedTiers.isEmpty then r.tiers else r.unlistedTiers))
  else r.tiers

def partBp (r : Part) (co : Json) : Int :=
  if r.denyFlags.any (fun k => boolField co k) ||
    !(r.requiredValues.all (fun (key, values) => values.contains (strField co key))) then 0 else
    (tiersFor r co).foldl (fun best (t : Int × Int × Int × Int) =>
      let ok := (decide (t.1 ≤ num co "participationBp") || (decide (0 ≤ t.2.1) && has co "participationCost"
          && decide (t.2.1 ≤ num co "participationCost")))
        && (decide (t.2.2.1 ≤ 0) || !has co "participationHeldDays" || decide (t.2.2.1 ≤ num co "participationHeldDays"))
      if ok then max best t.2.2.2 else best) 0

def srcOk (r : Part) (co : Json) : Bool :=
  !has co "dividendSourceTaxRateBp" || decide (r.minSourceRateBp ≤ num co "dividendSourceTaxRateBp") ||
    (!r.sourceRateOverrideValues.isEmpty && r.sourceRateOverrideValues.all (fun (key, values) => values.contains (strField co key)))
def propOk (r : Part) (co : Json) : Bool := !(r.noPropertyRich && boolField co "participationPropertyRich")
def hybOf (r : Part) (co : Json) (x : Int) : Int :=
  if r.antiHybrid then pos (x - pos (num co "dividendsDeductibleAtSource")) else x

def tonDeemed (t : Ton) (nt : Int) : Int :=
  (t.bands.foldl (fun (acc : Int × Int) (b : Int × Int) =>
    let hi := if b.1 < 0 then nt else min nt b.1
    (max acc.1 hi, acc.2 + pos (hi - acc.1) * b.2 * 365)) (0, 0)).2 / (t.perTons * 100)

def tiers (ts : List (Int × Int)) (x : Int) : Int :=
  (ts.foldl (fun (acc : Int × Int) (b : Int × Int) =>
    let hi := if b.1 < 0 then x else min x b.1
    (max acc.1 hi, acc.2 + bpOf (pos (hi - acc.1)) b.2)) (0, 0)).2

def flagsOf (co : Json) : List String :=
  (arrField co "flags").toList.filterMap (fun j => match j with | .str s => some s | _ => none)
def kindIs (g : CanonGlobal) (k : String) : Bool :=
  strField g.raw "entityKind" == k || (flagsOf (coJ g)).contains k

def turnOn (p : P) (g : CanonGlobal) : Option Turn :=
  match p.turn with
  | some t =>
    let co := coJ g
    if boolField co "turnoverRegime" && decide (num co "turnover" ≤ t.maxTurnover) && decide (t.minTurnover ≤ num co "turnover")
       && (decide (t.maxEmployees < 0) || decide (num co "employees" ≤ t.maxEmployees)) then some t else none
  | none => none

def leftOf (b e a : Int) : Int := pos (b + a - e)

def capOf (either : Bool) (cs : List Int) : Option Int :=
  match cs.filter (fun c => decide (0 ≤ c)) with
  | [] => none
  | c :: rest => some (rest.foldl (fun m x => if either then max m x else min m x) c)

/-- donations: (allowed deduction, added back, additional deduction) -/
def donParts (r : Don) (co : Json) (base0 : Int) : Int × Int × Int :=
  let d := pos (num co "charitableDonations")
  if !r.deductible then (0, d, 0) else
  let inc := pos (base0 + d)
  let turn := pos (num co "turnover") + (if r.withPayroll then pos (num co "payroll") else 0)
  let cs := [if r.capProfitBp < 0 then -1 else bpOf inc r.capProfitBp,
             if r.capTurnoverBp < 0 then -1 else bpOf turn r.capTurnoverBp, r.capAbs]
  let allowed0 := match capOf r.either cs with | some c => min d c | none => d
  let allowed := if r.floorProfitBp < 0 then allowed0 else pos (allowed0 - bpOf inc r.floorProfitBp)
  (allowed, d - allowed, bpOf allowed r.extraBp)

/-- (exempt, added back, dividends taken out of the model's own participation rule) -/
def deltas (p : P) (g : CanonGlobal) : Int × Int × Bool :=
  let co := coJ g
  let base0 := num co "profit" + num co "addBacks" - num co "exemptIncome"
  let divOn := (has co "participationHeldDays" || has co "participationCost" || p.divAlways) && p.div.isSome
  let eDiv := match p.div with
    | some r => if divOn then
        let tot := pos (num co "dividendsReceived")
        (match p.fdiv with
         | some f =>
           let fo := min tot (pos (num co "foreignDividendsReceived"))
           bpOf (tot - fo) (partBp r co) + (if f.onlyFlag != "" && !boolField co f.onlyFlag then fo
             else if srcOk f co then bpOf (hybOf f co fo) (partBp f co) else 0)
         | none => bpOf (hybOf r co tot) (partBp r co))
      else 0
    | none => 0
  let eGain := match p.gain with
    | some r => if has co "shareGain" && propOk r co then bpOf (pos (num co "shareGain")) (partBp r co) else 0
    | none => 0
  let eLiq := match p.liq with
    | some r => if has co "liquidationGain" && propOk r co then bpOf (pos (num co "liquidationGain")) (partBp r co) else 0
    | none => 0
  let eIp := match p.ip with
    | some r => if has co "ipRegimeIncome" then
        let nx := if r.nexus && has co "ipNexusBp" then max 0 (min 10000 (num co "ipNexusBp")) else 10000
        tiers r.tiers (bpOf (pos (num co "ipRegimeIncome")) nx)
      else 0
    | none => 0
  let eTon := match p.ton with
    | some t => if has co "shippingProfit" || has co "netTonnage" then bpOf (num co "shippingProfit") t.exemptBp else 0
    | none => 0
  let aTon := match p.ton with
    | some t => if has co "netTonnage" then tonDeemed t (pos (num co "netTonnage")) else 0
    | none => 0
  let eRd := match p.rd with
    | some r => if has co "rdSpend" then tiers r.extra (pos (num co "rdSpend")) else 0
    | none => 0
  let aRing := match p.ring with
    | some _ => if has co "ringFencedLoss" then pos (num co "ringFencedLoss") else 0
    | none => 0
  let eCoop := match p.coop with
    | some _ => if has co "patronageRefunds" && kindIs g "cooperative" then min (pos (num co "patronageRefunds")) (pos base0) else 0
    | none => 0
  let aLoan := match p.loan with
    | some r => if has co "shareholderLoans" && decide (0 ≤ r.deemedRateBp) then
        bpOf (pos (num co "shareholderLoans")) (pos (r.deemedRateBp - num co "shareholderLoanRateBp")) else 0
    | none => 0
  let (eDon, aDon) := match p.don with
    | some r => if has co "charitableDonations" then
        let q := donParts r co base0
        (q.2.2, q.2.1)
      else (0, 0)
    | none => (0, 0)
  let eNid := match p.nid with
    | some r => if has co "qualifyingEquity" then
        let n0 := bpOf (pos (num co "qualifyingEquity")) r.rateBp
        let n1 := if r.capProfitBp < 0 then n0 else min n0 (bpOf (pos base0) r.capProfitBp)
        if r.capAbs < 0 then n1 else min n1 r.capAbs
      else 0
    | none => 0
  let eAm := match p.amort with
    | some r => if has co "acquiredIntangiblesCost" then
        let m0 := (pos (num co "acquiredIntangiblesCost") * r.num) / r.den
        if r.capProfitBp < 0 then m0 else min m0 (bpOf (pos base0) r.capProfitBp)
      else 0
    | none => 0
  let eTerr := match p.terr with
    | some r => if has co "foreignSourceProfit" then bpOf (pos (num co "foreignSourceProfit")) r.exemptBp else 0
    | none => 0
  let e1 := eDiv + eGain + eIp + eTon + eRd + eCoop + eDon + eNid + eAm + eTerr + eLiq
  let a1 := aTon + aRing + aLoan + aDon
  let eReit := match p.reit with
    | some r => if has co "distributedBp" && kindIs g "reit" && decide (r.minDistBp ≤ num co "distributedBp")
        && !(r.noDomesticProperty && decide (0 < num co "domesticPropertyHeld")) then
        (if r.exempt then leftOf base0 e1 a1
         else min (leftOf base0 e1 a1) (bpOf (pos (num co "profit")) (min 10000 (num co "distributedBp"))))
      else 0
    | none => 0
  let e2 := e1 + eReit
  let eGrp := match p.grp with
    | some r => if has co "groupLossClaimed" && decide (r.minStakeBp ≤ num co "groupStakeBp") then
        let claimed := bpOf (pos (num co "groupLossClaimed")) r.lossShareBp
        let bounded := if r.foreignCapProfitBp >= 0 && strField co "groupLossSource" == "foreign" then
          if has co "foreignGroupLosses" then 0 else min claimed (bpOf (pos (num co "profit")) r.foreignCapProfitBp)
          else claimed
        min bounded (leftOf base0 e2 a1) else 0
    | none => 0
  let e3 := e2 + eGrp
  let eHol := match p.hol with
    | some h => if has co "incentiveYear" then
        let y := num co "incentiveYear"
        match h.sched.find? (fun (q : Int × Int × Int) => decide (q.1 ≤ y) && decide (y ≤ q.2.1)) with
        | some q => bpOf (leftOf base0 e3 a1) q.2.2
        | none => 0
      else 0
    | none => 0
  (e3 + eHol, a1, divOn && (num co "dividendsReceived" != 0))

def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)

def adjCo (p : P) (g : CanonGlobal) : Json :=
  let co0 := coJ g
  let co := p.alias.foldl (fun c (q : String × String) =>
    if has c q.1 && !has c q.2 && c.getObjValD q.1 != Json.bool false && c.getObjValD q.1 != toJson (0 : Int) then c.setObjVal! q.2 (c.getObjValD q.1) else c) co0
  let co := p.flagAlias.foldl (fun c (q : String × String) =>
    if boolField c q.1 && !(flagsOf c).contains q.2 then
      c.setObjVal! "flags" (Json.arr (((arrField c "flags").toList ++ [Json.str q.2]).toArray)) else c) co
  let d := deltas p g
  let e := d.1
  let a := d.2.1
  let co1 := if d.2.2 then setI co "dividendsReceived" 0 else co
  if p.byProfit then (if e == 0 && a == 0 then co1 else setI co1 "profit" (num co "profit" - e + a))
  else
    let c := if e == 0 then co1 else setI co1 "exemptIncome" (num co "exemptIncome" + e)
    if a == 0 then c else setI c "addBacks" (num co "addBacks" + a)

def adj (p : P) (g : CanonGlobal) : CanonGlobal :=
  if actsOn p g then
    let co := adjCo p g
    { g with company := parseCompany co, raw := g.raw.setObjVal! "company" co }
  else g

def isCit (c : Charge) : Bool := c.oecd == .cit && c.bearer == .entity

def wrapF (p : P) (f : Family) : Family :=
  { f with run := fun args g prev =>
      if actsOn p g then
        if (turnOn p g).isSome then (f.run args g prev).filter (fun c => !isCit c)
        else f.run args (adj p g) prev
      else f.run args g prev }

def extraCharges (p : P) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let co := coJ g
  let base0 := num co "profit" + num co "addBacks" - num co "exemptIncome"
  let cit := (prev.filter isCit).foldl (fun s c => s + c.due) 0
  let rdC := match p.rd with
    | some r => if has co "rdSpend" && r.creditBp != 0 then
        let b := pos (num co "rdSpend")
        let b1 := if r.creditBaseCap < 0 then b else min b r.creditBaseCap
        let c0 := bpOf b1 r.creditBp
        let c1 := if r.creditCap < 0 then c0 else min c0 r.creditCap
        let c := if r.refundable then c1 else min c1 (pos cit)
        if c == 0 then [] else [flatCharge .cit r.tax (0 - c) (statute := r.statute) (base := b1)]
      else []
    | none => []
  let donC := match p.don with
    | some r => if has co "charitableDonations" && r.creditBp != 0 then
        let d := pos (num co "charitableDonations")
        let inc := pos (base0 + d)
        let b0 := if r.creditBaseCapProfitBp < 0 then d else min d (bpOf inc r.creditBaseCapProfitBp)
        let b1 := match capOf true [if r.creditBaseCapTurnoverBp < 0 then -1 else bpOf (pos (num co "turnover")) r.creditBaseCapTurnoverBp,
            r.creditBaseCapAbs] with | some m => min b0 m | none => b0
        let c0 := if r.creditTiers.isEmpty then bpOf b1 r.creditBp else tiers r.creditTiers b1
        let cs := [if r.creditCapTurnoverBp < 0 then -1 else bpOf (pos (num co "turnover")) r.creditCapTurnoverBp, r.creditCapAbs]
        let c1 := match capOf r.creditEither cs with | some m => min c0 m | none => c0
        let c2 := if r.creditCapTaxBp < 0 then c1 else min c1 (bpOf (pos cit) r.creditCapTaxBp)
        let c := min c2 (pos cit)
        if c == 0 then [] else [flatCharge .cit r.tax (0 - c) (statute := r.statute) (base := b1)]
      else []
    | none => []
  let tC := match turnOn p g with
    | some t => [flatCharge .cit t.tax (tiers t.bands (pos (num co "turnover"))) (statute := t.statute) (base := pos (num co "turnover"))]
    | none => []
  let lC := match p.loan with
    | some r => if has co "shareholderLoans" && num co "shareholderLoans" != 0 && r.chargeBp != 0 then
        [flatCharge .cit r.tax (bpOf (pos (num co "shareholderLoans")) r.chargeBp) (statute := r.statute) (base := pos (num co "shareholderLoans"))]
      else []
    | none => []
  let sC := match p.assoc with
    | some r => if has co "associatedCompanies" && decide (0 < num co "associatedCompanies") then
        let k := 1 + num co "associatedCompanies"
        let b := pos base0
        let d := tiers (r.bands.map (fun (q : Int × Int) => (if q.1 < 0 then q.1 else q.1 / k, q.2))) b - tiers r.bands b
        if d == 0 then [] else [flatCharge .cit r.tax d (statute := r.statute) (base := b)]
      else []
    | none => []
  rdC ++ donC ++ tC ++ lC ++ sC

def extra (p : P) : Family :=
  { name := "concept inputs (company)", covers := [],
    run := fun _ g prev => if actsOn p g then extraCharges p g prev else [] }

def wrap (p : P) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapF p) ++ [extra p] }

theorem wrapF_off (p : P) (f : Family) (args : List String) (g : CanonGlobal) (prev : List Charge)
    (h : actsOn p g = false) : (wrapF p f).run args g prev = f.run args g prev := by
  simp [wrapF, h]

theorem extra_off (p : P) (args : List String) (g : CanonGlobal) (prev : List Charge)
    (h : actsOn p g = false) : (extra p).run args g prev = [] := by
  simp [extra, h]

theorem adj_off (p : P) (g : CanonGlobal) (h : actsOn p g = false) : adj p g = g := by
  simp [adj, h]
