import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.FamilyIds

/-!
# France: securities disposal assessment (1100)

2025 CSG effective-year correction: CSS L136-8 I2, "A10,6% pour les
contributions sociales mentionnées aux articles L.136-6 et L.136-7".
Law2025-1403 art12 II1 applies the L136-6 rate "A compter de l'imposition
des revenus de l'année2025"; II2 separately dates L136-7 placement products
from1January2026. Ordinary assessed securities gains fall within L136-6 Ie:
"Des plus-values, gains en capital et profits soumis à l'impôt sur le revenu".
Held official DILA XML, fetched2026-11-27, archive2026-11-08:
https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000053278668
version2025-12-31..2026-06-27, SHA256
2135cd516071f4d6f123f0b9eed3a04fb0ef72489f9cdbf60b52785e54a53cc1.
2026 unchanged: same I2 rate in LEGIARTI000054336623, from2026-06-27,
SHA25691799cceb9b9ccf0a0d5f04d66e507103c566d5c378a0a8470a147e79a28696f.
CGI200 A1B1: "Le taux forfaitaire ... est fixé à12,8%"; current ordinary
PFU component unchanged. The existing aggregate becomes31.4% in bothyears
by replacing CSG9.2% with10.6%; other levy components are unchanged.

This correction concerns the nominal rate in the existing ordinary disposal
branch. It does not establish collection minima, foreign social affiliation,
exempt accounts, a scale election or special deferred gains. Non-priced asset
classes below remain unassessed. Full source/condition ledger:
jobs/ownfrb/fr_securities_csg_0545.sources.json.
The guards are regression examples, not independent legal evidence.
-/

namespace FrGlobal.F2Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Plus-values mobilières (PFU + prélèvements sociaux) (reviewer F2)"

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
  -- CSS L136-8 I2 / loi2025-1403 art12 II1: "A compter de l'imposition des revenus de l'année2025".
  [{ tax := "Plus-values mobilières (PFU + prélèvements sociaux)", kinds := [.listedShares, .unlistedShares, .bonds], rate := some { bands := [{ rateNum := 157 }], rateDen := 500 }, statute := "CGI art.200 A1B1; CSS L136-6 Ie, L136-8 I2; loi2025-1403 art12 II1: CSG10.6% on assessed2025 securities gains; existing nominal PFU/social aggregate31.4%" },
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
          (event := "disposals") (onDisposal := true) (statute := c.statute)
    | _, _ => []

def notesOf (cs : List DCls) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (cs.zipIdx.filterMap fun (c, k) =>
    match c.unpriced with
    | some why => if (g.disposals.filter fun d => classIdx cs d == some k).isEmpty then none
        else some ("1100 " ++ c.tax ++ ": not computed: " ++ why)
    | none => none)
  ++ (g.disposals.zipIdx.filterMap fun (d, i) =>
    if (classIdx cs d).isNone then some ("1100 Plus-values mobilières (PFU + prélèvements sociaux): disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): no rule for it (grade C)") else none)

/-- CGI art. 150 VH bis I, II B and art. 200 C: the gains of a resident individual on disposals of crypto-assets
for consideration are taxed at the flat rate of 12.8 %, and bear the social levies on capital income (CSS
L. 136-6, L. 136-8: 18.6 % with the CSG of 10.6 % from 2025 income), 31.4 % together; no tax when the year's
disposals do not exceed 305 euros. Read from `disposals[]` records of kind "crypto": the year's gains and losses
are netted, and `cost` is the part of the total acquisition price that art. 150 VH bis III gives to the sale. -/
def cryptoCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let raws := (TaxKernel.K.«disposals».arr g.raw).toList
  let ds := (g.disposals.zipIdx.filter fun (_, i) => TaxKernel.K.«kind».str (raws.getD i Lean.Json.null) == "crypto").map (·.1)
  let net := isum (ds.map fun d => d.proceeds - d.cost - d.costs)
  if ds.isEmpty || net <= 0 || isum (ds.map (·.proceeds)) <= 305 then [] else
  [charge .pit "Plus-values sur actifs numériques (12,8 % + prélèvements sociaux)" net id (fun v => divR .down (v * 157) 500)
    (event := "crypto disposals") (statute := "CGI art. 150 VH bis I, II B, III, art. 200 C (12,8 %); CSS art. L136-6, L136-8 (18,6 %)")]

def family25 : Family := Family.withFamilyId ( { name := name, covers := [], run := fun _ g _ => charges classes25 g ++ cryptoCharges g }) FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen
def family26 : Family := Family.withFamilyId ( { name := name, covers := [], run := fun _ g _ => charges classes26 g ++ cryptoCharges g }) FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":12},{\"kind\":\"bonds\",\"proceeds\":500000,\"cost\":450000,\"heldMonths\":12}]}") == [47100]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"cost\":150000,\"heldMonths\":12},{\"kind\":\"unlistedShares\",\"proceeds\":400000,\"cost\":100000,\"heldMonths\":12}]}") == [78500]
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

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: France, 2026)
#guard (classes26.head?.bind (·.rate)).map (fun r => (r.bands.map (·.rateNum), r.rateDen)) == some ([157], 500)

end FrGlobal.F2Gains0
