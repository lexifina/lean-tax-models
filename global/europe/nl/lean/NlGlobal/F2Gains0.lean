import TaxKernel.Global2

/-!
# NL 0: Inkomstenbelasting box 2 (aanmerkelijk belang) (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `disposals`.
2025: Gains of individuals (PwC Netherlands reviewed 7.7.2025 and 29.5.2026; Deloitte 2025 and 2026): gains on savings and investments (portfolio shares, other assets) are not taxed as such; box 3 instead taxes a deemed return on the 1 January assets at 36 % above a personal exemption of EUR 57,684 (2025) / 59,357 (2026); gains on a substantial interest (box 2) are taxed at 24.5 % on the first EUR 67,804 (2025) / 68,843 (2026) of box 2 income and 31 % above; the sale of a residence is not taxed. The box 3 deemed-return percentages are fixed after each year and are left out of these params.
2026: Gains of individuals (PwC Netherlands reviewed 7.7.2025 and 29.5.2026; Deloitte 2025 and 2026): gains on savings and investments (portfolio shares, other assets) are not taxed as such; box 3 instead taxes a deemed return on the 1 January assets at 36 % above a personal exemption of EUR 57,684 (2025) / 59,357 (2026); gains on a substantial interest (box 2) are taxed at 24.5 % on the first EUR 67,804 (2025) / 68,843 (2026) of box 2 income and 31 % above; the sale of a residence is not taxed. The box 3 deemed-return percentages are fixed after each year and are left out of these params.
Parameters:
* box 2 scale on substantial-interest gains (with other box 2 income), EUR: [[67804, '24.5'], [-1, '31']] (2025) -> [[68843, '24.5'], [-1, '31']] (2026, from 2026-01-01); Wet IB 2001 art. 2.12, 4.6
* Vermogenswinst (box 3 / eigen woning): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace NlGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Inkomstenbelasting box 2 (aanmerkelijk belang) (F2)"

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
  [{ tax := "Inkomstenbelasting box 2 (aanmerkelijk belang)", kinds := [.listedShares, .unlistedShares], stakeAtLeast := 500, rate := some { bands := [{ upTo := 67804, rateNum := 49 }, { rateNum := 62 }], rateDen := 200 }, statute := "Wet IB 2001 art. 2.12, 4.6 (box 2: 24.5 % to EUR 67,804, 31 % above; 2025)" },
   { tax := "Vermogenswinst (box 3 / eigen woning)", kinds := [.listedShares, .unlistedShares, .bonds, .home, .realEstate, .land, .deposits, .business, .pensionFund, .vehicle, .other], statute := "Wet IB 2001 hfst. 5 (box 3: a deemed return on the assets, gains not taxed as such); own home in box 1" }]

def classes26 : List DCls :=
  [{ tax := "Inkomstenbelasting box 2 (aanmerkelijk belang)", kinds := [.listedShares, .unlistedShares], stakeAtLeast := 500, rate := some { bands := [{ upTo := 68843, rateNum := 49 }, { rateNum := 62 }], rateDen := 200 }, statute := "Wet IB 2001 art. 2.12 (box 2: 24.5 % to EUR 68,843, 31 % above; 2026)" },
   { tax := "Vermogenswinst (box 3 / eigen woning)", kinds := [.listedShares, .unlistedShares, .bonds, .home, .realEstate, .land, .deposits, .business, .pensionFund, .vehicle, .other], statute := "Wet IB 2001 hfst. 5 (box 3: a deemed return on the assets, gains not taxed as such); own home in box 1" }]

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
    if (classIdx cs d).isNone then some ("1100 Inkomstenbelasting box 2 (aanmerkelijk belang): disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":60,\"stakeBp\":1000}]}") == [243592]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":60,\"stakeBp\":1000}]}") == [243525]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end NlGlobal.F2Gains0
