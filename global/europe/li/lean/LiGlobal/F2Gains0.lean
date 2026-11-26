import TaxKernel.Global2

/-!
# LI 0: Grundstücksgewinnsteuer (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `disposals`.
2025: SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). Art. 15 Abs. 2 Bst. n, o (participation gains exempt) and the Grundstücksgewinnsteuer articles unchanged; PwC 9.6.2026: real-estate gains taxed separately at the singles income tax rate (about 3-24 %). 2025 entry C (gains not routed), still not built.
2026: SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). Art. 15 Abs. 2 Bst. n, o (participation gains exempt) and the Grundstücksgewinnsteuer articles unchanged; PwC 9.6.2026: real-estate gains taxed separately at the singles income tax rate (about 3-24 %). 2025 entry C (gains not routed), still not built.
Parameters:
* Kapitalgewinn (bewegliches Privatvermögen): None (2025) -> None (2026); 
* Grundstücksgewinnsteuer: None (2025) -> None (2026); 
* Grundstücksgewinnsteuer: {'bands': [[15855, '0', 0], [21140, '3', -477], [42280, '9', -1743], [73990, '12', -3012], [105700, '15', -5232], [137410, '18', -8403], [169120, '39/2', -10464], [211400, '21', -13002], [-1, '24', -19344]], 'whole': True} (2025) -> {'bands': [[15855, '0', 0], [21140, '3', -477], [42280, '9', -1743], [73990, '12', -3012], [105700, '15', -5232], [137410, '18', -8403], [169120, '39/2', -10464], [211400, '21', -13002], [-1, '24', -19344]], 'whole': True} (2026); 
* Kapitalgewinn (andere): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace LiGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Grundstücksgewinnsteuer (F2)"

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
  [{ tax := "Kapitalgewinn (bewegliches Privatvermögen)", kinds := [.listedShares, .unlistedShares, .bonds, .vehicle, .other], statute := "SteG Art. 15 Abs. 2 Bst. m, o (exempt)" },
   { tax := "Grundstücksgewinnsteuer", kinds := [.home, .realEstate, .land], mainHome := some true, unpriced := some "a self-used home whose proceeds are reinvested in Liechtenstein within two years is deferred on request (not an input)", statute := "SteG Art. 36 Abs. 3 Bst. d" },
   { tax := "Grundstücksgewinnsteuer", kinds := [.home, .realEstate, .land], perDisposal := true, rate := some { bands := [{ upTo := 15855 }, { upTo := 21140, rateNum := 6, fixed := -477 }, { upTo := 42280, rateNum := 18, fixed := -1743 }, { upTo := 73990, rateNum := 24, fixed := -3012 }, { upTo := 105700, rateNum := 30, fixed := -5232 }, { upTo := 137410, rateNum := 36, fixed := -8403 }, { upTo := 169120, rateNum := 39, fixed := -10464 }, { upTo := 211400, rateNum := 42, fixed := -13002 }, { rateNum := 48, fixed := -19344 }], rateDen := 200, whole := true }, statute := "SteG Art. 42, 43, 19 Abs. 1 Bst. a (tariff rate x gain - deduction, plus the 200 % surcharge: 3 x)" },
   { tax := "Kapitalgewinn (andere)", kinds := [.deposits, .business, .pensionFund], unpriced := some "gains on this kind of asset (business assets) are not in the research", statute := "SteG" }]

def classes26 : List DCls :=
  [{ tax := "Kapitalgewinn (bewegliches Privatvermögen)", kinds := [.listedShares, .unlistedShares, .bonds, .vehicle, .other], statute := "SteG Art. 15 Abs. 2 Bst. m, o (exempt)" },
   { tax := "Grundstücksgewinnsteuer", kinds := [.home, .realEstate, .land], mainHome := some true, unpriced := some "a self-used home whose proceeds are reinvested in Liechtenstein within two years is deferred on request (not an input)", statute := "SteG Art. 36 Abs. 3 Bst. d" },
   { tax := "Grundstücksgewinnsteuer", kinds := [.home, .realEstate, .land], perDisposal := true, rate := some { bands := [{ upTo := 15855 }, { upTo := 21140, rateNum := 6, fixed := -477 }, { upTo := 42280, rateNum := 18, fixed := -1743 }, { upTo := 73990, rateNum := 24, fixed := -3012 }, { upTo := 105700, rateNum := 30, fixed := -5232 }, { upTo := 137410, rateNum := 36, fixed := -8403 }, { upTo := 169120, rateNum := 39, fixed := -10464 }, { upTo := 211400, rateNum := 42, fixed := -13002 }, { rateNum := 48, fixed := -19344 }], rateDen := 200, whole := true }, statute := "SteG Art. 42, 43, 19 Abs. 1 Bst. a (tariff rate x gain - deduction, plus the 200 % surcharge: 3 x)" },
   { tax := "Kapitalgewinn (andere)", kinds := [.deposits, .business, .pensionFund], unpriced := some "gains on this kind of asset (business assets) are not in the research", statute := "SteG" }]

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
    if (classIdx cs d).isNone then some ("1100 Grundstücksgewinnsteuer: disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == [76656]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"land\",\"proceeds\":120000,\"cost\":100000,\"heldMonths\":60},{\"kind\":\"realEstate\",\"proceeds\":400000,\"cost\":300000,\"heldMonths\":60}]}") == [123, 9768]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":60}]}") == [76656]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"land\",\"proceeds\":120000,\"cost\":100000,\"heldMonths\":60},{\"kind\":\"realEstate\",\"proceeds\":400000,\"cost\":300000,\"heldMonths\":60}]}") == [123, 9768]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":120,\"mainHome\":true}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end LiGlobal.F2Gains0
