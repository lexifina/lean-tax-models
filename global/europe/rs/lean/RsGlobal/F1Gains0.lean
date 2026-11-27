import TaxKernel.Global2

/-!
# RS 0: Porez na kapitalni dobitak (15 %) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `disposals`. PwC Serbia 7.8.2026; ZPDG čl. 72a t. 5 read in the Paragraf text to 80/2026.
2025: capital gains of individuals 15 %, exempt after ten consecutive years of holding (ZPDG čl. 72a t. 5; PwC Serbia 7.8.2026; the PIT amendments of 2025-26 do not touch them)
2026: capital gains 15 %, ten-year holding exemption, unchanged in 2026 (ZPDG Paragraf text to 80/2026; PwC 7.8.2026)
Parameters:
* capital gains rate; holding exemption: 15 (2025) -> 15 (2026); ZPDG čl. 72a, 72-74

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace RsGlobal.F1Gains0
open TaxKernel TaxKernel.Global

def name : String := "1100 Porez na kapitalni dobitak (15 %) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def tax : String := "Porez na kapitalni dobitak (15 %)"
def statute25 : String := "Zakon o porezu na dohodak građana čl. 72-74, 72a st. 1 t. 5, 77, 78 st. 1 (SG RS 24/2001–109/2025): 15 % of net positive capital gain after same-year capital-loss offset (čl. 78 st. 1); held 10+ consecutive years exempt (čl. 72a st. 1 t. 5)"
def statute26 : String := "Zakon o porezu na dohodak građana čl. 72-74, 72a st. 1 t. 5, 77, 78 st. 1 (SG RS 24/2001–109/2025, unamended in 2026): 15 % of net positive capital gain after same-year capital-loss offset (čl. 78 st. 1); held 10+ consecutive years exempt (čl. 72a st. 1 t. 5)"

def inScope (d : Disposal) : Bool := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business].contains d.kind && decide (d.heldMonths ≤ 119)

/-- ZPDG čl. 74 st. 15: acquisition cost is revalued by the consumer price index from acquisition to disposal
("Nabavna cena iz stava 1. ovog člana uvećava se godišnjim indeksom potrošačkih cena od dana sticanja do dana prenosa,
prema podacima republičkog organa nadležnog za poslove statistike."). Applied when `indexBp ≠ 10000` is supplied. -/
def indexedGain (d : Disposal) : Int :=
  let adjCost := if d.indexBp == 10000 then d.cost else divR .halfUp (d.cost * d.indexBp) 10000
  d.proceeds - adjCost - d.costs

/-- ZPDG čl. 78 st. 1: same-year capital losses offset same-year capital gains across in-scope disposals ("Kapitalni gubitak ostvaren prodajom jednog prava, udela ili hartije od vrednosti, može se prebiti sa kapitalnim dobitkom ostvarenim prodajom drugog prava, udela ili hartije od vrednosti."). -/
def gains (ds : List Disposal) : Int := pos (isum ((ds.filter inScope).map indexedGain))

def rate25 : PropRate := { bands := [{ rateNum := 3 }], rateDen := 20 }
def rate26 : PropRate := { bands := [{ rateNum := 3 }], rateDen := 20 }

def charges (r : PropRate) (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (g.disposals.filter inScope).isEmpty then [] else
  [charge .pit tax (isum ((g.disposals.filter inScope).map indexedGain)) (fun _ => gains g.disposals) (fun v => r.due v)
     (event := "disposals") (statute := st)]

def notesOf (g : CanonGlobal) : List String :=
  []
  ++ (if g.entity == .household && !g.disposals.isEmpty then ["1100 Porez na kapitalni dobitak (15 %, ZPDG čl. 72-79): 10-year holding exemption (čl. 72a(1)(5)), CPI cost indexation when indexBp given (čl. 74(15)), and same-year loss offset (čl. 78(1)) applied; intra-year chronological loss-before-gain ordering & 5-year loss carryforward (čl. 78(2)-(3)), sovereign/NBS bonds & family-transfer exemptions (čl. 72a(1)(1)-(4),(6)), and 90-day/12-month dwelling reinvestment exemption (čl. 79) not modelled; a disposal without heldMonths is taken as held under 10 years"] else [])

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges rate25 statute25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges rate26 statute26 g }
def notes25 (g : CanonGlobal) : List String := notesOf g
def notes26 (g : CanonGlobal) : List String := notesOf g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [165000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24}]}") == [15000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":199000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [149850]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [165000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24}]}") == [15000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":199000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [149850]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

-- ZPDG art. 74(15) CPI cost indexation guard (2025 & 2026): proceeds 5M, cost 2M, indexBp 12500 -> adjCost 2.5M -> gain 2.5M -> 15% = 375 000
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":2000000,\"heldMonths\":60,\"indexBp\":12500}]}") == [375000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":2000000,\"heldMonths\":60,\"indexBp\":12500}]}") == [375000]

end RsGlobal.F1Gains0
