import IeGlobal.Pit
import IeGlobal.Y2026.Pit.Params
import TaxKernel.Global2.Dated

/-!
# IE 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (TCA 1997 Part 19 (CGT 33 %)): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Capital gains tax (pass 6)
Source: PwC Worldwide Tax Summaries, Ireland, Individual - Income determination, accessed 2025-06-13 (an archived copy; `law/pwc_indincome_wb2025.txt`).
* CGT 33 % (40 % on some fund and life-policy interests)
* annual exemption EUR 1 270 per individual
-/

namespace IeGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Taxes Consolidation Act 1997 s. 532 ("All forms of property shall be assets for the purposes of the Capital Gains Tax Acts"),
s. 28(1)/(3) (33 %, FA 2013 s. 43), s. 31, s. 601 (annual individual exemption EUR 1 270).
Applies to shares, bonds, and generic other chargeable assets (land/buildings are charged separately in MF.lean). -/
def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds || d.kind == .other)
/-- TCA 1997 ss. 21(3), 78(1)-(3), 78(6), 532: a company is chargeable to corporation tax (not CGT, except
development land under s. 649 at the same 33 % rate) on chargeable gains across shares, bonds, land/buildings
and other chargeable assets, without the individual s. 601 EUR 1,270 exemption or s. 604 PPR exemption. -/
def p6cgCoSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds || d.kind == .other || d.kind.isRealEstate)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgCoBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgCoSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 3300).tax {} b

/-! ### The 2026 key: 31 % from 7 October 2026 (MQ3, 12 Dec 2026, law fix)
TCA 1997 s. 28(3) as amended by Financial Resolution No. 3 (Dáil Éireann, 6 October 2026; statutory effect under the
Provisional Collection of Taxes Act 1927; law/fr2026_no3_cgt_dail_20261006.txt): "by the substitution of “31 per cent”
for “33 per cent”", "in respect of disposals of assets made on or after 7 October 2026" (Finance (No. 2) Bill 2026 s. 41,
as passed by the Dáil 25.11.2026). Rates: `IeTax26.cgtRate` (33 %), `IeTax26.cgtRateFrom7Oct2026` (31 %), both anchored.
s. 78(2)-(3) (Revenue Notes for Guidance Part 4, FA 2025 edition, law/tca_nfg_part04_fa2025.txt): a company's chargeable
gains are grossed up so that corporation tax equals the notional CGT "as if the company were liable to capital gains tax
on those gains", so company disposals from 7.10.2026 bear 31 % too. The sale date of disposal `i` is its record's
`"date"`, else the line's event date (kernel `eventDate`: the line's `"date"`, else 1 July of its tax year). -/
def p6cgSaleDate (g : CanonGlobal) (i : Nat) : String :=
  let d := TaxKernel.K.«date».str ((TaxKernel.K.«disposals».arr g.raw).getD i Lean.Json.null)
  if decide (10 ≤ d.length) then d else eventDate g
/-- disposal `i` is made on or after 7 October 2026 (the 31 % rate) -/
def p6cgNew (g : CanonGlobal) (i : Nat) : Bool := IeTax26.cgtRateOn (p6cgSaleDate g i) == IeTax26.cgtRateFrom7Oct2026
/-- net gains of the disposals `sel` picks, made before / on or after 7 October 2026 -/
def p6cgSplit (sel : Disposal → Bool) (g : CanonGlobal) : Int × Int :=
  let xs := g.disposals.zipIdx.filter (fun (d, _) => sel d)
  (isum ((xs.filter fun (_, i) => !p6cgNew g i).map (·.1.gain)), isum ((xs.filter fun (_, i) => p6cgNew g i).map (·.1.gain)))
/-- the 33 % and 31 % taxable amounts of net gains `a` (to 6.10.2026) and `b` (from 7.10.2026) less the exemption `e`:
s. 31 sets a loss on either side against the year's gains; losses and the exemption go to the 33 % gains first (the
order most beneficial to the taxpayer, assumed: grade B) -/
def p6cgTaxable2 (a b e : Int) : Int × Int :=
  let a1 := if b < 0 then a + b else a
  let b1 := if a < 0 then b + a else b
  (pos (pos a1 - e), pos (pos b1 - pos (e - pos a1)))
def p6cgTax2 (t : Int × Int) : Int := p6cgSecTax t.1 + (Schedule.flat IeTax26.cgtRateFrom7Oct2026).tax {} t.2
-- provenance: statute (TCA 1997 s. 28(3) as amended by Financial Resolution No. 3 of 6.10.2026, via anchors
-- anchor_IeTax26_cgtRate_2026 and anchor_IeTax26_cgtRateFrom7Oct2026; s. 601 EUR 1,270): EUR 10,000 before and EUR 10,000
-- from 7.10.2026, exemption 1,270: 8,730 x 33 % + 10,000 x 31 % = 2,880.90 + 3,100 = 5,980.90; a 2,000 loss after
-- 7.10.2026 reduces the 33 % gains: (8,000 - 1,270) x 33 % = 2,220.90
#guard p6cgTaxable2 1000000 1000000 127000 == (873000, 1000000)
#guard p6cgTax2 (p6cgTaxable2 1000000 1000000 127000) == 598090
#guard p6cgTax2 (p6cgTaxable2 1000000 (-200000) 127000) == 222090

/-- TCA 1997 s.601: Revenue Part19, Finance Act2025 edition, s.601(1)-(2):
"only the amount of net chargeable gains over €1,270 is to be chargeable".
The fixed €1,270 is also published by Revenue on7October2026.
Ordinary disposals of person0 share one exemption with the existing land charge.
An explicit grant under s.598/599 excludes s.601 relief (s.601(5)).
Concurrent household aggregate gains and other owners need joint allocation. -/
def p6cgSecAllowance (g : CanonGlobal) : Int :=
  if g.entity == .company || g.household.capitalGains != 0 ||
      g.disposals.any (fun d => d.person != 0) ||
      (g.raw.getObjValAs? Bool "ieCgtRetirementReliefGranted").toOption.getD
        ((g.household.bool? "ieCgtRetirementReliefGranted").getD false) then 0 else
  let land := pos (isum ((g.disposals.filter fun d =>
    d.kind.isRealEstate && !(d.kind == .home && d.mainHome)).map (·.gain)))
  pos (1270 - land)

def p6cgSecTaxable (g : CanonGlobal) : Int :=
  pos (p6cgSecBase g.disposals - p6cgSecAllowance g)
def p6cgChargeName (ds : List Disposal) : String :=
  let hasOther := ds.any (fun d => d.kind == .other)
  let hasSec := ds.any (fun d => d.kind.isShares || d.kind == .bonds)
  if hasOther && !hasSec then "Capital gains tax (other assets)"
  else if hasOther then "Capital gains tax (securities and other assets)"
  else "Capital gains tax (securities)"
/-- `split`: the 2026 key, where disposals made on or after 7 October 2026 bear 31 % (see `p6cgSaleDate`); a line with
none of them computes exactly as the 2025 family. -/
def p6cgChargesAt (split : Bool) (g : CanonGlobal) : List Charge :=
  if g.disposals.isEmpty then [] else
  let anyNew (sel : Disposal → Bool) : Bool := split && g.disposals.zipIdx.any (fun (d, i) => sel d && p6cgNew g i)
  if g.entity == .company && anyNew p6cgCoSel then
    let rawGain := isum ((g.disposals.filter p6cgCoSel).map (·.gain))
    let (a, b) := p6cgSplit p6cgCoSel g
    let t := p6cgTaxable2 a b 0
    [charge .cit "Corporation tax on chargeable gains" rawGain (fun _ => t.1 + t.2) (fun _ => p6cgTax2 t) (event := s!"disposals {g.year}") (onDisposal := true) (statute := "Taxes Consolidation Act 1997 ss. 21(3), 78(1)-(3), 78(6), 532, 28(3) (effective corporation tax rate on company chargeable gains = the CGT rate: 33 % (FA 2013 s. 43) on disposals to 6.10.2026, 31 % on disposals on or after 7.10.2026 (Financial Resolution No. 3 of 6.10.2026; Finance (No. 2) Bill 2026 s. 41)); no s. 601 individual exemption")]
  else if g.entity != .company && anyNew p6cgSecSel then
    let (a, b) := p6cgSplit p6cgSecSel g
    let t := p6cgTaxable2 a b (p6cgSecAllowance g)
    [charge .pit (p6cgChargeName g.disposals) (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => t.1 + t.2) (fun _ => p6cgTax2 t) (event := s!"disposals {g.year}") (onDisposal := true) (statute := "Taxes Consolidation Act 1997 s. 532, s. 28(3) (33 %, FA 2013 s. 43, on disposals to 6.10.2026; 31 % on disposals on or after 7.10.2026, Financial Resolution No. 3 of 6.10.2026, Finance (No. 2) Bill 2026 s. 41), s. 31, s. 601 (annual exemption EUR 1 270, set against the 33 % gains first)")]
  else
  if g.entity == .company then
    -- TCA 1997 ss. 21(3), 78(1)-(3), 78(6), 28(3) (FA 2013 s. 43: 33 % effective CT rate on company chargeable gains)
    let rawGain := isum ((g.disposals.filter p6cgCoSel).map (·.gain))
    let taxable := p6cgCoBase g.disposals
    [charge .cit "Corporation tax on chargeable gains" rawGain (fun _ => taxable) (fun _ => p6cgSecTax taxable) (event := s!"disposals {g.year}") (onDisposal := true) (statute := "Taxes Consolidation Act 1997 ss. 21(3), 78(1)-(3), 78(6), 532, 28(3) (FA 2013 s. 43: 33 % effective corporation tax rate on company chargeable gains; no s. 601 individual exemption)")]
  else
    [charge .pit (p6cgChargeName g.disposals) (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecTaxable g) (fun _ => p6cgSecTax (p6cgSecTaxable g)) (event := s!"disposals {g.year}") (onDisposal := true) (statute := "Taxes Consolidation Act 1997 s. 532, s. 28(3) (33 %, FA 2013 s. 43), s. 601 (annual exemption EUR 1 270)")]

def p6cgCharges (g : CanonGlobal) : List Charge := p6cgChargesAt false g

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Capital gains tax", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

set_option linter.unusedVariables false in
/-- The 2026 key (MQ3, 12 Dec 2026): as `families`, with disposals made on or after 7 October 2026 at 31 % (TCA 1997
s. 28(3) as amended by Financial Resolution No. 3 of 6 October 2026; sale date: `p6cgSaleDate`). -/
def families2026 : List Family :=
  [{ name := "1100 Capital gains tax", covers := [],
     run := fun args g prev =>
       p6cgChargesAt true g }]

def absent : List Absent :=
  []

def notes : List String := ["IE annual individual CGT exemption: TCA1997 s.601; Revenue Notes for Guidance Part19, Finance Act2025 edition; Revenue CGT calculation guidance published7October2026: EUR1270 each year."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.disposals.isEmpty then ["1100 securities disposals of person0 use the EUR1270 annual exemption remaining after the existing land charge; simultaneous household capitalGains or other disposal owners require joint allocation and receive no additional securities exemption here. ieCgtRetirementReliefGranted=true records a grant under TCA1997 s.598/599 and excludes the securities exemption. Cross-category losses and losses brought forward are not set off by this layer. Rate: TCA 1997 s. 28(3) 33 %; on the 2026 key disposals made on or after 7 October 2026 (the disposal's \"date\", else the line's event date, 1 July when undated) bear 31 % (Financial Resolution No. 3 of 6.10.2026; Finance (No. 2) Bill 2026 s. 41), with losses and the annual exemption set against the 33 % gains first (assumed most beneficial order, grade B)."] else [])
  ++ (if g.entity == .company && !g.disposals.isEmpty then ["1200 company chargeable gains: taxed to corporation tax at the CGT rate (33 %; on the 2026 key 31 % for disposals on or after 7.10.2026) under TCA 1997 ss. 21(3), 78(1)-(3) without s. 601 individual exemption or s. 604 PPR relief; s. 626B participation exemption on disposals (see company.shareGain), s. 649 separate CGT assessment on development land (same 33 % rate), and losses brought forward not modelled"] else [])
  ++ (if g.entity != .company && g.disposals.any (·.kind.isRealEstate) then ["1100 land and buildings (33 %, principal private residence relief) not modelled: the relief's conditions are not in the B source"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .other) then ["1100 other assets: taxed as chargeable assets under TCA 1997 s. 532 & s. 28(3) (33 %) with shared s. 601 EUR 1,270 exemption; s. 602 chattel (EUR 2,540) and s. 603 wasting-chattel exemptions require asset-type facts not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate || d.kind == .other)) then ["1100 gains on other assets (business, vehicles) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 33000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0
#guard p6cgSecTax (p6cgCoBase [{ kind := .land, proceeds := 200000, cost := 100000, heldMonths := 12 }]) == 33000
#guard p6cgSecTax (p6cgCoBase [{ kind := .land, proceeds := 200000, cost := 100000 }, { kind := .listedShares, proceeds := 80000, cost := 100000 }]) == 26400
#guard ((p6cgCharges { id := "t", year := 2025, entity := .company, household := { id := "t", year := 2025, adults := [] }, disposals := [{ kind := .land, proceeds := 200000, cost := 100000 }] }).map (fun c => (c.oecd, c.due))) == [(.cit, 33000)]

end IeGlobal.Capital
