import TaxKernel.Global2

/-!
# RU 0: НДФЛ на доходы от продажи имущества и ценных бумаг (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `disposals`. (2026-11-23 RW1).
2025: Rates (НК ст. 224 п. 1.1): 13 % up to 2,400,000 RUB of the annual base of the resident, 15 % above; same in 2025 and 2026 (R20 read all 45 laws naming the НК). Exemption conditions changed from 1.1.2026 by 425-ФЗ (holding of 3 / 5 years must be continuous; 5-year share exemption restated, ст. 217 п. 17.2) and 15-ФЗ. Construction: brackets_on_base on the net gain (disposals), exemption by holding years, with the 2026 continuity condition not modelled (no input).
2026: Rates (НК ст. 224 п. 1.1): 13 % up to 2,400,000 RUB of the annual base of the resident, 15 % above; same in 2025 and 2026 (R20 read all 45 laws naming the НК). Exemption conditions changed from 1.1.2026 by 425-ФЗ (holding of 3 / 5 years must be continuous; 5-year share exemption restated, ст. 217 п. 17.2) and 15-ФЗ. Construction: brackets_on_base on the net gain (disposals), exemption by holding years, with the 2026 continuity condition not modelled (no input).
Parameters:
* НДФЛ на доходы от продажи недвижимости (владение свыше 3 лет): None (2025) -> None (2026); 
* НДФЛ на доходы от продажи акций (владение свыше 5 лет): None (2025) -> None (2026); 
* НДФЛ rates on gains of residents (ст. 224 п. 1.1): [[2400000, '13'], [-1, '15']] (2025) -> [[2400000, '13'], [-1, '15']] (2026); НК ст. 224 п. 1.1
* НДФЛ (прочие активы): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace RuGlobal.G3Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 НДФЛ на доходы от продажи имущества и ценных бумаг (G3)"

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
  [{ tax := "НДФЛ на доходы от продажи недвижимости (владение свыше 3 лет)", kinds := [.home, .realEstate, .land], heldMore := 36, statute := "НК РФ ст. 217.1 п. 2-4 (минимальный срок владения 3 года, в иных случаях 5 лет)" },
   { tax := "НДФЛ на доходы от продажи акций (владение свыше 5 лет)", kinds := [.unlistedShares], heldMore := 60, statute := "НК РФ ст. 217 п. 17.2 (доли участия в уставном капитале российских организаций и акции, указанные в п. 2 ст. 284.2, владение свыше 5 лет; F4: listed shares are no longer presumed to qualify: the paragraph names Russian organisations and the shares of ст. 284.2 п. 2, whose conditions a disposal line does not state)" },
   { tax := "НДФЛ на доходы от продажи имущества и ценных бумаг", kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business], rate := some { bands := [{ upTo := 2400000, rateNum := 13 }, { rateNum := 15 }], rateDen := 100 }, statute := "НК РФ ст. 224 п. 1.1 (13 % to 2 400 000 RUB of the annual base, 15 % above), ст. 217.1, 217 п. 17.2" },
   { tax := "НДФЛ (прочие активы)", kinds := [.deposits, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset (movables held less than 3 years, deposits, pension assets) are not in the research", statute := "НК РФ" }]

def classes26 : List DCls :=
  [{ tax := "НДФЛ на доходы от продажи недвижимости (владение свыше 3 лет)", kinds := [.home, .realEstate, .land], heldMore := 36, statute := "НК РФ ст. 217.1 п. 2-4 (минимальный срок владения 3 года, в иных случаях 5 лет)" },
   { tax := "НДФЛ на доходы от продажи акций (владение свыше 5 лет)", kinds := [.unlistedShares], heldMore := 60, statute := "НК РФ ст. 217 п. 17.2 (доли участия в уставном капитале российских организаций и акции, указанные в п. 2 ст. 284.2, владение свыше 5 лет; F4: listed shares are no longer presumed to qualify: the paragraph names Russian organisations and the shares of ст. 284.2 п. 2, whose conditions a disposal line does not state)" },
   { tax := "НДФЛ на доходы от продажи имущества и ценных бумаг", kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business], rate := some { bands := [{ upTo := 2400000, rateNum := 13 }, { rateNum := 15 }], rateDen := 100 }, statute := "НК РФ ст. 224 п. 1.1 (13 % to 2 400 000 RUB of the annual base, 15 % above), ст. 217.1, 217 п. 17.2" },
   { tax := "НДФЛ (прочие активы)", kinds := [.deposits, .pensionFund, .vehicle, .other], unpriced := some "gains on this kind of asset (movables held less than 3 years, deposits, pension assets) are not in the research", statute := "НК РФ" }]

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
    if (classIdx cs d).isNone then some ("1100 НДФЛ на доходы от продажи имущества и ценных бумаг: disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [19500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":24}]}") == [552000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":48}]}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":4000000,\"cost\":1000000,\"heldMonths\":40,\"mainHome\":true}]}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":72}]}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":30}]}") == [104000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":10000000,\"cost\":1000000,\"heldMonths\":12}]}") == [1302000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [19500]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":24}]}") == [552000]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":48}]}") == []
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":4000000,\"cost\":1000000,\"heldMonths\":40,\"mainHome\":true}]}") == []
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":72}]}") == []
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"unlistedShares\",\"proceeds\":900000,\"cost\":100000,\"heldMonths\":30}]}") == [104000]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":10000000,\"cost\":1000000,\"heldMonths\":12}]}") == [1302000]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end RuGlobal.G3Gains0
