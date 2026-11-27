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

/-- National Wet IB 2001 arts.2.7,4.12,8.1(1)(b),8.8,8.10,2025/2026:
"het gezamenlijke bedrag" includes Box 2; "De algemene heffingskorting geldt
voor iedere belastingplichtige". Art.4.6(a): "ten minste 5%"; art.4.19(1):
"de overdrachtsprijs verminderd met de verkrijgingsprijs".
Held official versions, original articles and hashes: ownnlb/Xa4d1133e_law.json.
https://wetten.overheid.nl/BWBR0011353/2025-01-01
SHA256 f7b2400ecf54cefe155b9a4d183ad9d3b420704952252babb15df9ae9f4bfa56
https://wetten.overheid.nl/BWBR0011353/2026-02-21
SHA256 7dfc78ef5d2156d0043c46df7c7a55d7708298fcf8096d120c0059a15004f11f
2026 index: Stcrt2025,40487 art.I(Z), effective1January2026,
SHA256 550808eebf3a28cb91879d5b8a34121a161574bd712f05a9419246650b19248f.
Ordinary recognised sales of one resident adult or a declared full-year married
resident couple are additional to nlBox2. WetIB2.17(3),(5)(b), both2025/2026:
"voor de helft ... voorzover zij daarvoor geen onderlinge verhouding hebben
gekozen"; joint item "het inkomen uit aanmerkelijk belang". No allocation
choice defaults to50/50; household nlBox2AllocationPct declares adult1's chosen
integer percentage0..100. Original dated articles/hash: ownnlb/X7d4d7b48_law.json.
The existing annual assessment supplies the tariff and eligible credits.
Other partner profiles, rollover/gift valuation and loss carry remain outside
this routing; no donation-marked line is reclassified by it. -/
def annualShare (d : Disposal) : Bool :=
  (d.kind == .listedShares || d.kind == .unlistedShares) && decide (500 ≤ d.stakeBp)

def annualScope (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
  (g.household.adults.length == 1 ||
    (g.household.adults.length == 2 && g.household.married)) && g.disposals.any annualShare &&
  !((arrField g.raw "disposals").toList.any (fun j => boolField j "donatedToCharity"))

def annualHousehold (g : CanonGlobal) (c : Canon) : Canon :=
  if !annualScope g then c else
  let gain := isum ((g.disposals.filter annualShare).map (·.gain))
  let amount := match c.raw.getObjValD "nlBox2" with
    | .num n => Lean.Json.num ⟨max 0 (n.mantissa + gain * (10 : Int) ^ n.exponent), n.exponent⟩
    | _ => Lean.toJson (pos gain)
  -- WetIB2.17(3): the declared full-year married profile defaults to halves.
  let raw := if c.adults.length == 2 && c.married && (c.int? "nlBox2AllocationPct").isNone then
      c.raw.setObjVal! "nlBox2AllocationPct" (Lean.toJson (50 : Int))
    else c.raw
  match parseCanon (raw.setObjVal! "nlBox2" amount) with
  | .ok c' => c'
  | .error _ => c

/-- WetIB5.2(1),(5),5.3(1),(2)(f),5.19(1), both2025/2026:
"aan het begin van het kalenderjaar (peildatum)"; "waarde in het economische
verkeer". The global Asset contract is a holding at valuation date, market value.
This narrow profile supplies ordinary taxable listed portfolio shares, no attached
asset debt, for one resident or the declared full-year married couple. All asset
records must satisfy it; mixed kinds, other owners and declared special classes
continue to require the national balances. Missing stakeBp declares the ordinary
portfolio class; stakeBp>=500 or nlBox3Excluded excludes this bridge. Values must
already apply legal exemptions/classification; receipts never imply a balance.
An explicit nlOtherAssets, including zero, is authoritative and is not added again.
Original articles, dated URLs and hashes: ownnlb/X83cf66ce_law.json. -/
def portfolioInput (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company || !(g.year == 2025 || g.year == 2026) ||
      !((g.household.adults.length == 1) ||
        (g.household.adults.length == 2 && g.household.married)) ||
      (g.household.int? "nlOtherAssets").isSome || g.assets.isEmpty then g else
  let rawAssets := (arrField g.raw "assets").toList
  let ordinary := g.assets.zipIdx |>.all fun (a, i) =>
    let raw := rawAssets[i]?.getD Lean.Json.null
    a.kind == .listedShares && a.debt == 0 && decide (a.person < g.household.adults.length) &&
      decide (intField raw "stakeBp" 0 < 500) && !boolField raw "nlBox3Excluded"
  if !ordinary then g else
  let amount := isum (g.assets.map (fun a => pos a.value))
  let raw := g.household.raw.setObjVal! "nlOtherAssets" (Lean.toJson amount)
  match parseCanon raw with
  | .ok h => { g with household := h, raw := g.raw.setObjVal! "household" raw }
  | .error _ => g

/-- Remove only the separately assessed share records from family inputs. The
master input keeps all disposals, preserving realised gains in gross resources. -/
def annualInput (g : CanonGlobal) : CanonGlobal :=
  let g := portfolioInput g
  if !annualScope g then g else
  let h := annualHousehold g g.household
  let ds := (arrField g.raw "disposals").toList.filter (fun j => !annualShare (parseDisposal j))
  { g with
    household := h
    disposals := g.disposals.filter (fun d => !annualShare d)
    raw := (g.raw.setObjVal! "household" h.raw).setObjVal! "disposals" (Lean.Json.arr ds.toArray) }

/-- Wet IB2.7/8.8: one annual assessment, including interactions with other
household components; the separate gross disposal charge is no longer booked. -/
def annualModel (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let g := portfolioInput g
      annualHousehold g (m.route g)
    families := m.families.map (fun f =>
      { f with run := fun args g previous => f.run args (annualInput g) previous }) }

def annualDated (d : DatedModel) : DatedModel :=
  { d with base := annualModel d.base, years := d.years.map annualModel }

end NlGlobal.F2Gains0
