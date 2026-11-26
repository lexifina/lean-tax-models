import TaxKernel.Global2

/-!
# MK 0: Данок на личен доход: капитална добивка (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`.
2025: north-macedonia-law ACTS.md screened for 2024-2026 acts (as R7 did for excise): no act amends the Закон за данокот на личен доход or the Закон за даноците на имот in 2024-26; tax/contribution acts of the period are excise (2024), global minimum tax (2025), motor-vehicle tax (amendment in force 11.1.2025), VAT (247/2025, 267/2025) and contributions (3/2025, 267/2025, 148/2026). (repo index screen; coverage of the Службен весник not proven complete). Capital gains of individuals (ЗДЛД) not amended in 2024-26.
2026: north-macedonia-law ACTS.md screened for 2024-2026 acts (as R7 did for excise): no act amends the Закон за данокот на личен доход or the Закон за даноците на имот in 2024-26; tax/contribution acts of the period are excise (2024), global minimum tax (2025), motor-vehicle tax (amendment in force 11.1.2025), VAT (247/2025, 267/2025) and contributions (3/2025, 267/2025, 148/2026). (repo index screen; coverage of the Службен весник not proven complete). Capital gains of individuals (ЗДЛД) not amended in 2024-26.
Parameters:
* Капитална добивка (хартии од вредност): None (2025) -> None (2026); 
* rate on capital gains of individuals: 10 (2025) -> 10 (2026); 
* Капитална добивка (недвижност): None (2025) -> None (2026); 
* Капитална добивка (недвижност): None (2025) -> None (2026); 
* Капитална добивка (недвижност): 10 (2025) -> 10 (2026); 
* Капитална добивка (недвижност): 10 (2025) -> 10 (2026); 
* Капитална добивка (друго): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MkGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Данок на личен доход: капитална добивка (F2)"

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
  [{ tax := "Капитална добивка (хартии од вредност)", kinds := [.listedShares, .unlistedShares, .bonds], heldMore := 24, statute := "Zakon za danokot na licen dohod (capital gains; PwC): securities held more than two years exempt" },
   { tax := "Капитална добивка (хартии од вредност)", kinds := [.listedShares, .unlistedShares, .bonds], net := false, ratioNum := 9, ratioDen := 10, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): 10 % on 90 % of the gain" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], heldMore := 60, statute := "Zakon za danokot na licen dohod (capital gains; PwC): real estate held more than five years exempt" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], mainHome := some true, heldMore := 36, statute := "Zakon za danokot na licen dohod (capital gains; PwC): real estate held more than three years and lived in exempt" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], mainHome := some true, net := false, ratioNum := 9, ratioDen := 10, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): home lived in, 10 % on 90 % of the gain" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], net := false, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): 10 %" },
   { tax := "Капитална добивка (друго)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research", statute := "Zakon za danokot na licen dohod (capital gains; PwC)" }]

def classes26 : List DCls :=
  [{ tax := "Капитална добивка (хартии од вредност)", kinds := [.listedShares, .unlistedShares, .bonds], heldMore := 24, statute := "Zakon za danokot na licen dohod (capital gains; PwC): securities held more than two years exempt" },
   { tax := "Капитална добивка (хартии од вредност)", kinds := [.listedShares, .unlistedShares, .bonds], net := false, ratioNum := 9, ratioDen := 10, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): 10 % on 90 % of the gain" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], heldMore := 60, statute := "Zakon za danokot na licen dohod (capital gains; PwC): real estate held more than five years exempt" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], mainHome := some true, heldMore := 36, statute := "Zakon za danokot na licen dohod (capital gains; PwC): real estate held more than three years and lived in exempt" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], mainHome := some true, net := false, ratioNum := 9, ratioDen := 10, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): home lived in, 10 % on 90 % of the gain" },
   { tax := "Капитална добивка (недвижност)", kinds := [.home, .realEstate, .land], net := false, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Zakon za danokot na licen dohod (capital gains; PwC): 10 %" },
   { tax := "Капитална добивка (друго)", kinds := [.deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset are not in the research", statute := "Zakon za danokot na licen dohod (capital gains; PwC)" }]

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
    if (classIdx cs d).isNone then some ("1100 Данок на личен доход: капитална добивка: disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [13500]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":36}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":30,\"mainHome\":true}]}") == [36000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":48,\"mainHome\":true}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":48}]}") == [40000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":72}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [13500]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":36}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":30,\"mainHome\":true}]}") == [36000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":48,\"mainHome\":true}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":48}]}") == [40000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":900000,\"cost\":500000,\"heldMonths\":72}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"business\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end MkGlobal.F2Gains0
