import TaxKernel.Global2
import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Gains

/-!
# UA 0: Податок на доходи фізичних осіб і військовий збір від продажу нерухомості (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`. (2026-11-23 RW1).
2025: PwC Ukraine 30.6.2026: real estate sold by a resident: the first sale in a calendar year is exempt if held over three years, otherwise 5 % PIT; movable property 5 % (one car sale a year exempt, third and later sales 18 %); non-residents 18 %; plus 5 % military levy (Law 4015-IX, from 1.12.2024, so the same in 2025 and 2026). Deloitte Ukraine 2025 and 2026: capital gains of individuals depend on the source of the gains; transfer of real estate carries no transfer tax but state duty and pension-fund contributions (1 % of the price of real estate purchases).
2026: PwC Ukraine 30.6.2026: real estate sold by a resident: the first sale in a calendar year is exempt if held over three years, otherwise 5 % PIT; movable property 5 % (one car sale a year exempt, third and later sales 18 %); non-residents 18 %; plus 5 % military levy (Law 4015-IX, from 1.12.2024, so the same in 2025 and 2026). Deloitte Ukraine 2025 and 2026: capital gains of individuals depend on the source of the gains; transfer of real estate carries no transfer tax but state duty and pension-fund contributions (1 % of the price of real estate purchases).
Parameters:
* ПДФО 5 % і військовий збір 5 % від продажу нерухомості (до 3 років володіння): 10 (2025) -> 10 (2026); 
* ПДФО від продажу нерухомості (понад 3 роки): None (2025) -> None (2026); 
* ПДФО (інші активи): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace UaGlobal.G3Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Податок на доходи фізичних осіб і військовий збір від продажу нерухомості (G3)"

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
  [{ tax := "ПДФО 5 % і військовий збір 5 % від продажу нерухомості (до 3 років володіння)", kinds := [.home, .realEstate, .land], heldAtMost := 36, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX: 5 % PIT + 5 % military levy on the gain of a resident on real estate held up to three years" },
   { tax := "ПДФО від продажу нерухомості (понад 3 роки)", kinds := [.home, .realEstate, .land], unpriced := some "real estate held over three years: the first sale of the calendar year is exempt, later sales 5 % + 5 % (the sale counter of the year is not an input)", statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX" },
   { tax := "ПДФО (інші активи)", kinds := [.listedShares, .unlistedShares, .bonds, .deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on movables and securities (5 % + 5 %; one car sale a year exempt, later 18 %; securities by their own rules) are not modelled: the sale counters and the instrument rules are not inputs", statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX" }]

def classes26 : List DCls :=
  [{ tax := "ПДФО 5 % і військовий збір 5 % від продажу нерухомості (до 3 років володіння)", kinds := [.home, .realEstate, .land], heldAtMost := 36, rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX: 5 % PIT + 5 % military levy on the gain of a resident on real estate held up to three years" },
   { tax := "ПДФО від продажу нерухомості (понад 3 роки)", kinds := [.home, .realEstate, .land], unpriced := some "real estate held over three years: the first sale of the calendar year is exempt, later sales 5 % + 5 % (the sale counter of the year is not an input)", statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX" },
   { tax := "ПДФО (інші активи)", kinds := [.listedShares, .unlistedShares, .bonds, .deposits, .business, .pensionFund, .vehicle, .other], unpriced := some "gains on movables and securities (5 % + 5 %; one car sale a year exempt, later 18 %; securities by their own rules) are not modelled: the sale counters and the instrument rules are not inputs", statute := "ПКУ ст. 172 (продаж нерухомості), ст. 1651 (військовий збір); Закон 4015-IX" }]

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
    if (classIdx cs d).isNone then some ("1100 Податок на доходи фізичних осіб і військовий збір від продажу нерухомості: disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (incomplete)") else none)

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":24}]}") == [400000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":4000000,\"cost\":1000000,\"heldMonths\":12},{\"kind\":\"land\",\"proceeds\":800000,\"cost\":500000,\"heldMonths\":30}]}") == [330000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":60}]}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":60}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":24}]}") == [400000]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":4000000,\"cost\":1000000,\"heldMonths\":12},{\"kind\":\"land\",\"proceeds\":800000,\"cost\":500000,\"heldMonths\":30}]}") == [330000]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":60}]}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":1000000,\"heldMonths\":60}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":10,\"cost\":5,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end UaGlobal.G3Gains0
