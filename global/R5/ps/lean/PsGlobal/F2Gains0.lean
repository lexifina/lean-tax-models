import TaxKernel.Global2

/-!
# PS 0: Income tax on gains (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`.
2025: Deloitte Palestinian Territories Highlights 2025 and 2026 (both updated January), individual taxation, same wording: gains of individuals are taxed at the regular PIT rates (5/10/15 % after the NIS 36,000 standard deduction, as the PIT model), but gains from the sale of investments not held for trading (shares, bonds, real property held as investment) are exempt. A household disposal of investment assets therefore bears no tax in either year; gains on trading assets join the PIT base.
2026: Deloitte Palestinian Territories Highlights 2025 and 2026 (both updated January), individual taxation, same wording: gains of individuals are taxed at the regular PIT rates (5/10/15 % after the NIS 36,000 standard deduction, as the PIT model), but gains from the sale of investments not held for trading (shares, bonds, real property held as investment) are exempt. A household disposal of investment assets therefore bears no tax in either year; gains on trading assets join the PIT base.
Parameters:
* Income tax on gains (trading assets): None (2025) -> None (2026); 
* Income tax on gains (investments exempt): 0 (2025) -> 0 (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace PsGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Income tax on gains (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-- A class of disposals: the asset kinds, main home, holding period (months) and stake (bp) it takes, gains netted within
the year or each positive gain, the taxable share, the rate (`none`: exempt), or a case not priced (listed). -/
structure DCls where
  tax : String
  kinds : List AssetKind
  mainHome : Option Bool := none
  heldMore : Int := -1
  heldAtMost : Int := -1
  stakeAtLeast : Int := -1
  stakeBelow : Int := -1
  net : Bool := true
  perDisposal : Bool := false
  ratioNum : Int := 1
  ratioDen : Int := 1
  rate : Option PropRate := none
  unpriced : Option String := none
  statute : String := ""

def DCls.takes (c : DCls) (d : Disposal) : Bool :=
  c.kinds.contains d.kind && (match c.mainHome with | none => true | some b => d.mainHome == b)
    && (decide (c.heldMore < 0) || decide (c.heldMore < (d.heldMonths : Int)))
    && (decide (c.heldAtMost < 0) || decide ((d.heldMonths : Int) ≤ c.heldAtMost))
    && (decide (c.stakeAtLeast < 0) || decide (c.stakeAtLeast ≤ d.stakeBp))
    && (decide (c.stakeBelow < 0) || decide (d.stakeBp < c.stakeBelow))

def classes25 : List DCls :=
  [{ tax := "Income tax on gains (trading assets)", kinds := [.business], unpriced := some "gains on assets held for trading join the PIT base (stacked on the PIT)", statute := "Income Tax Decree-Law 8/2011" },
   { tax := "Income tax on gains (investments exempt)", kinds := [.listedShares, .unlistedShares, .bonds, .home, .realEstate, .land, .deposits, .pensionFund, .vehicle, .other], rate := some { bands := [{}], rateDen := 1 }, statute := "Income Tax Decree-Law 8/2011 (gains on investments not held for trading exempt: a cited zero)" }]

def classes26 : List DCls :=
  [{ tax := "Income tax on gains (trading assets)", kinds := [.business], unpriced := some "gains on assets held for trading join the PIT base (stacked on the PIT)", statute := "Income Tax Decree-Law 8/2011" },
   { tax := "Income tax on gains (investments exempt)", kinds := [.listedShares, .unlistedShares, .bonds, .home, .realEstate, .land, .deposits, .pensionFund, .vehicle, .other], rate := some { bands := [{}], rateDen := 1 }, statute := "Income Tax Decree-Law 8/2011 (gains on investments not held for trading exempt: a cited zero)" }]

/-- The first class that takes the disposal. -/
def classIdx (cs : List DCls) (d : Disposal) : Option Nat := (cs.zipIdx.find? fun (c, _) => c.takes d).map (·.2)

def gainsOf (c : DCls) (ds : List Disposal) : Int :=
  if c.net then pos (isum (ds.map (·.gain))) else isum (ds.map fun d => pos d.gain)

def charges (cs : List DCls) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  cs.zipIdx.flatMap fun (c, k) =>
    let ds := g.disposals.filter fun d => classIdx cs d == some k
    match c.unpriced, c.rate with
    | none, some r =>
      if ds.isEmpty then [] else
      (if c.perDisposal then ds.map (fun d => [d]) else [ds]).map fun part =>
        charge .pit c.tax (isum (part.map (·.gain))) (fun _ => divR .down (gainsOf c part * c.ratioNum) c.ratioDen) (fun v => r.due v)
          (event := "disposals") (statute := c.statute)
    | _, _ => []

def notesOf (cs : List DCls) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (cs.zipIdx.filterMap fun (c, k) =>
    match c.unpriced with
    | some why => if (g.disposals.filter fun d => classIdx cs d == some k).isEmpty then none
        else some ("1100 " ++ c.tax ++ ": not computed: " ++ why)
    | none => none)
  ++ (g.disposals.zipIdx.filterMap fun (d, i) =>
    if (classIdx cs d).isNone then some ("1100 Income tax on gains: disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":500000,\"cost\":100000,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":500000,\"cost\":100000,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":500000,\"cost\":100000,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":500000,\"cost\":100000,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end PsGlobal.F2Gains0
