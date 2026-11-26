import TaxKernel.Global2

/-!
# FR 0: Plus-values mobilières (PFU + prélèvements sociaux) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`.
2025: Deloitte France Highlights 2025 (updated February 2025) and 2026 (updated February 2026), individual Capital gains: gains on movable assets (securities, bonds) bear the flat 12.8 % income tax plus social contributions of 17.2 % in 2025 and 18.6 % in 2026 (31.4 %, "increased from 30% in 2025"; the 2026 social security financing law raised the CSG on capital income); gains on immovable property bear a 19 % flat rate plus 17.2 % social contributions in both years, with the principal residence exempt and holding-period exemptions, and a surtax of 2 % to 6 % on net taxable real-estate gains above EUR 50,000 (building land excluded). Start date of the 18.6 % taken as 1.1.2026 (Deloitte 2026 contrasts it with 2025).
2026: Deloitte France Highlights 2025 (updated February 2025) and 2026 (updated February 2026), individual Capital gains: gains on movable assets (securities, bonds) bear the flat 12.8 % income tax plus social contributions of 17.2 % in 2025 and 18.6 % in 2026 (31.4 %, "increased from 30% in 2025"; the 2026 social security financing law raised the CSG on capital income); gains on immovable property bear a 19 % flat rate plus 17.2 % social contributions in both years, with the principal residence exempt and holding-period exemptions, and a surtax of 2 % to 6 % on net taxable real-estate gains above EUR 50,000 (building land excluded). Start date of the 18.6 % taken as 1.1.2026 (Deloitte 2026 contrasts it with 2025).
Parameters:
* gains on movable assets (securities, bonds): income tax + social contributions: 30 (2025) -> 31.4 (2026, from 2026-01-01); CGI art. 200 A (PFU 12.8 %); CSS art. L136-6, L136-8 (CSG)
* Plus-values immobilières (résidence principale): None (2025) -> None (2026); 
* Plus-values immobilières: None (2025) -> None (2026); 
* Plus-values (autres actifs): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace FrGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Plus-values mobilières (PFU + prélèvements sociaux) (F2)"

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
  [{ tax := "Plus-values mobilières (PFU + prélèvements sociaux)", kinds := [.listedShares, .unlistedShares, .bonds], rate := some { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "CGI art. 200 A (PFU 12.8 %); CSS art. L136-6, L136-8 (17.2 %)" },
   { tax := "Plus-values immobilières (résidence principale)", kinds := [.home, .realEstate, .land], mainHome := some true, statute := "CGI art. 150 U II 1 (principal residence exempt)" },
   { tax := "Plus-values immobilières", kinds := [.home, .realEstate, .land], unpriced := some "19 % + 17.2 % after the holding-period allowances, plus the 2-6 % surtax above EUR 50,000: the allowances are not in the research", statute := "CGI art. 150 U, 200 B, 1609 nonies G" },
   { tax := "Plus-values (autres actifs)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research", statute := "CGI" }]

def classes26 : List DCls :=
  [{ tax := "Plus-values mobilières (PFU + prélèvements sociaux)", kinds := [.listedShares, .unlistedShares, .bonds], rate := some { bands := [{ rateNum := 157 }], rateDen := 500 }, statute := "CGI art. 200 A (PFU 12.8 %); CSS art. L136-6, L136-8 as raised by the LFSS 2026 (18.6 %)" },
   { tax := "Plus-values immobilières (résidence principale)", kinds := [.home, .realEstate, .land], mainHome := some true, statute := "CGI art. 150 U II 1 (principal residence exempt)" },
   { tax := "Plus-values immobilières", kinds := [.home, .realEstate, .land], unpriced := some "19 % + 17.2 % after the holding-period allowances, plus the 2-6 % surtax above EUR 50,000: the allowances are not in the research", statute := "CGI art. 150 U, 200 B, 1609 nonies G" },
   { tax := "Plus-values (autres actifs)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research", statute := "CGI" }]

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
    if (classIdx cs d).isNone then some ("1100 Plus-values mobilières (PFU + prélèvements sociaux): disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [45000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"cost\":150000,\"heldMonths\":12},{\"kind\":\"unlistedShares\",\"proceeds\":400000,\"cost\":100000,\"heldMonths\":12}]}") == [75000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [47100]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"cost\":150000,\"heldMonths\":12},{\"kind\":\"unlistedShares\",\"proceeds\":400000,\"cost\":100000,\"heldMonths\":12}]}") == [78500]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end FrGlobal.F2Gains0
