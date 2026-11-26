import TaxKernel.Global2

/-!
# IT 0: Imposta sostitutiva sulle plusvalenze (redditi diversi) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`.
2025: Deloitte Italy Highlights 2025 (updated January 2025) and 2026 (updated March 2026), individual Capital gains: a flat 26 % applies to gains (shares, bonds) in both years; gains on Italian immovable property are miscellaneous income at the progressive IRPEF rates (or 26 % on request to the notary), exempt if held more than five years, and the main abode is exempt; crypto-asset gains 26 % in 2025 (the EUR 2,000 threshold removed) and 33 % from 1.1.2026 (budget law 2025, L. 207/2024), with exceptions keeping 26 %.
2026: Deloitte Italy Highlights 2025 (updated January 2025) and 2026 (updated March 2026), individual Capital gains: a flat 26 % applies to gains (shares, bonds) in both years; gains on Italian immovable property are miscellaneous income at the progressive IRPEF rates (or 26 % on request to the notary), exempt if held more than five years, and the main abode is exempt; crypto-asset gains 26 % in 2025 (the EUR 2,000 threshold removed) and 33 % from 1.1.2026 (budget law 2025, L. 207/2024), with exceptions keeping 26 %.
Parameters:
* gains on shares and other securities: 26 (2025) -> 26 (2026); 
* Plusvalenze immobiliari (abitazione principale): None (2025) -> None (2026); 
* Plusvalenze immobiliari (oltre cinque anni): None (2025) -> None (2026); 
* Plusvalenze immobiliari: None (2025) -> None (2026); 
* Plusvalenze (altre attività): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ItGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Imposta sostitutiva sulle plusvalenze (redditi diversi) (F2)"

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
  [{ tax := "Imposta sostitutiva sulle plusvalenze (26 %)", kinds := [.listedShares, .unlistedShares, .bonds], rate := some { bands := [{ rateNum := 13 }], rateDen := 50 }, statute := "DPR 917/1986 art. 67-68; D.Lgs. 461/1997 art. 5 (26 %)" },
   { tax := "Plusvalenze immobiliari (abitazione principale)", kinds := [.home, .realEstate, .land], mainHome := some true, statute := "DPR 917/1986 art. 67 (1) b (main abode exempt)" },
   { tax := "Plusvalenze immobiliari (oltre cinque anni)", kinds := [.home, .realEstate, .land], heldMore := 60, statute := "DPR 917/1986 art. 67 (1) b (held more than five years: outside the tax)" },
   { tax := "Plusvalenze immobiliari", kinds := [.home, .realEstate, .land], unpriced := some "real estate held up to five years: IRPEF rates (stacked on the income) or 26 % on request", statute := "DPR 917/1986 art. 67 (1) b; L. 266/2005 art. 1 c. 496" },
   { tax := "Plusvalenze (altre attività)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research (crypto-assets 26 % / 33 % are not an asset kind of the input)", statute := "DPR 917/1986 art. 67" }]

def classes26 : List DCls :=
  [{ tax := "Imposta sostitutiva sulle plusvalenze (26 %)", kinds := [.listedShares, .unlistedShares, .bonds], rate := some { bands := [{ rateNum := 13 }], rateDen := 50 }, statute := "DPR 917/1986 art. 67-68; D.Lgs. 461/1997 art. 5 (26 %)" },
   { tax := "Plusvalenze immobiliari (abitazione principale)", kinds := [.home, .realEstate, .land], mainHome := some true, statute := "DPR 917/1986 art. 67 (1) b (main abode exempt)" },
   { tax := "Plusvalenze immobiliari (oltre cinque anni)", kinds := [.home, .realEstate, .land], heldMore := 60, statute := "DPR 917/1986 art. 67 (1) b (held more than five years: outside the tax)" },
   { tax := "Plusvalenze immobiliari", kinds := [.home, .realEstate, .land], unpriced := some "real estate held up to five years: IRPEF rates (stacked on the income) or 26 % on request", statute := "DPR 917/1986 art. 67 (1) b; L. 266/2005 art. 1 c. 496" },
   { tax := "Plusvalenze (altre attività)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research (crypto-assets 26 % / 33 % are not an asset kind of the input)", statute := "DPR 917/1986 art. 67" }]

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
    if (classIdx cs d).isNone then some ("1100 Imposta sostitutiva sulle plusvalenze (redditi diversi): disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [39000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":30,\"mainHome\":true}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":72}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":24}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":24}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"other\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"other\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [39000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":30,\"mainHome\":true}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":72}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":24}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":24}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"other\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"other\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end ItGlobal.F2Gains0
