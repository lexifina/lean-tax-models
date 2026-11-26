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
def statute25 : String := "Zakon o porezu na dohodak građana čl. 72-74, čl. 72a t. 5 (Paragraf text to 80/2026): 15 % of each positive gain; held ten years or more: exempt (čl. 72a t. 5)"
def statute26 : String := "Zakon o porezu na dohodak građana čl. 72-74, čl. 72a t. 5 (Paragraf text to 80/2026): 15 % of each positive gain; held ten years or more: exempt (čl. 72a t. 5)"

def inScope (d : Disposal) : Bool := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business].contains d.kind && decide (d.heldMonths ≤ 119)

/-- The gains taxed: each positive gain (losses not offset). -/
def gains (ds : List Disposal) : Int := isum ((ds.filter inScope).map fun d => pos d.gain)

def rate25 : PropRate := { bands := [{ rateNum := 3 }], rateDen := 20 }
def rate26 : PropRate := { bands := [{ rateNum := 3 }], rateDen := 20 }

def charges (r : PropRate) (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (g.disposals.filter inScope).isEmpty then [] else
  [charge .pit tax (isum ((g.disposals.filter inScope).map (·.gain))) (fun _ => gains g.disposals) (fun v => r.due v)
     (event := "disposals") (statute := st)]

def notesOf (g : CanonGlobal) : List String :=
  []
  ++ (if g.entity == .household && !g.disposals.isEmpty then ["1100 Porez na kapitalni dobitak (15 %): the offset of losses and the exemptions other than ten years of holding (čl. 72a) were not read: each positive gain taxed (an upper bound); a disposal without heldMonths is taken as held under ten years"] else [])

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges rate25 statute25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges rate26 statute26 g }
def notes25 (g : CanonGlobal) : List String := notesOf g
def notes26 (g : CanonGlobal) : List String := notesOf g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [165000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24}]}") == [15000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":199000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [150000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [165000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":300000,\"cost\":200000,\"heldMonths\":24}]}") == [15000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":199000,\"cost\":200000,\"heldMonths\":24},{\"kind\":\"realEstate\",\"proceeds\":5000000,\"cost\":4000000,\"heldMonths\":60},{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":3000000,\"heldMonths\":130}]}") == [150000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"deposits\",\"proceeds\":10,\"cost\":5}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end RsGlobal.F1Gains0
