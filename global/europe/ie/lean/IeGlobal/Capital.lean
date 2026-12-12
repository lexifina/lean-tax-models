import IeGlobal.Pit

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
def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.disposals.isEmpty then [] else
  if g.entity == .company then
    -- TCA 1997 ss. 21(3), 78(1)-(3), 78(6), 28(3) (FA 2013 s. 43: 33 % effective CT rate on company chargeable gains)
    let rawGain := isum ((g.disposals.filter p6cgCoSel).map (·.gain))
    let taxable := p6cgCoBase g.disposals
    [charge .cit "Corporation tax on chargeable gains" rawGain (fun _ => taxable) (fun _ => p6cgSecTax taxable) (event := s!"disposals {g.year}") (statute := "Taxes Consolidation Act 1997 ss. 21(3), 78(1)-(3), 78(6), 532, 28(3) (FA 2013 s. 43: 33 % effective corporation tax rate on company chargeable gains; no s. 601 individual exemption)")]
  else
    [charge .pit (p6cgChargeName g.disposals) (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecTaxable g) (fun _ => p6cgSecTax (p6cgSecTaxable g)) (event := s!"disposals {g.year}") (statute := "Taxes Consolidation Act 1997 s. 532, s. 28(3) (33 %, FA 2013 s. 43), s. 601 (annual exemption EUR 1 270)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Capital gains tax", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["IE annual individual CGT exemption: TCA1997 s.601; Revenue Notes for Guidance Part19, Finance Act2025 edition; Revenue CGT calculation guidance published7October2026: EUR1270 each year."]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.disposals.isEmpty then ["1100 securities disposals of person0 use the EUR1270 annual exemption remaining after the existing land charge; simultaneous household capitalGains or other disposal owners require joint allocation and receive no additional securities exemption here. ieCgtRetirementReliefGranted=true records a grant under TCA1997 s.598/599 and excludes the securities exemption. Cross-category losses and losses brought forward are not set off by this layer. The existing 33% rate is retained; Revenue reports31% for most disposals from7October2026 but its amending provision has not been verified."] else [])
  ++ (if g.entity == .company && !g.disposals.isEmpty then ["1200 company chargeable gains: taxed to corporation tax at 33 % under TCA 1997 ss. 21(3), 78(1)-(3) without s. 601 individual exemption or s. 604 PPR relief; s. 626B participation exemption on disposals (see company.shareGain), s. 649 separate CGT assessment on development land (same 33 % rate), and losses brought forward not modelled"] else [])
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
