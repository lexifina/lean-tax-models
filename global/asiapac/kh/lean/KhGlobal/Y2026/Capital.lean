import KhGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Cambodia 2026: capital gains of individuals.
Official GDT Prakas 1130 (31 December 2025), articles 2–5, 7–10 and 18; Khmer
PDF SHA256 e94fc47ac2b8cf217648cd85de9c7cf7b582a2b2de8bcb6dabc9b1767c8486e8.
Source: https://www.tax.gov.kh/u6rhf7ogbi6/gdtstream/db67bc15-3ee3-40ca-9ae4-4ca5caaca0d4
Article 5: ២០ (ម្ភៃ) ភាគរយ (20 percent).
Article 18(1): direct transfers of leases, investment assets, goodwill, intellectual
property and foreign currency from ថ្ងៃទី១ ខែមករា ឆ្នាំ២០២៦ (1 January 2026).
Article 3(4)(c) includes shares, bonds and securities as investment assets.
Article 18(3), មូលធនដោយប្រយោល, concerns INDIRECT transfers under separate provisions.
Article 18(2): immovable-property gains from ថ្ងៃទី១ ខែមករា ឆ្នាំ២០២៧ (1 January 2027);
the inactive immovable definitions below are retained, not enabled for 2026.
The ordinary case here is a private resident individual's direct disposal with
allowable documented costs supplied by the caller. Residence/source and treaty
exceptions, indirect transfers, full share-base/retained-income adjustments and
self-assessment business distinctions are not fully computed. Companies use CIT.
Owner evidence and original-language conditions: global/owners/KH/EXIT_AND_CGT_LAW.md.
The published non-immovable annex amounts are checked with explicit statutory classes.
Earlier four `other` example inputs are retained as incomplete-classification probes.
See owners/KH/CAPITAL_CLASS_LAW.md; no declared-class charge is applied to unknown assets.
-/

namespace KhGlobal.Y2026
open TaxKernel TaxKernel.Global

def immovable (d : Disposal) : Bool := [AssetKind.home, .realEstate, .land].contains d.kind
def inScope (d : Disposal) : Bool := ![AssetKind.deposits, .pensionFund, .vehicle].contains d.kind
/-- Prakas1130 art3(4): a declared statutory asset class is required. The kernel
maps unrecognized strings to `other`, so the raw kind must distinguish these
classes. `immovableLease` excludes movable financial and special leases;
`intellectualProperty` declares commercial-use IP under art3(4)(ង).
Original words, date, hash and remaining conditions: owners/KH/CAPITAL_CLASS_LAW.md. -/
def classifiedCapital (g : CanonGlobal) (d : Disposal) (k : Nat) : Bool :=
  if [AssetKind.listedShares, .unlistedShares, .bonds].contains d.kind then true
  else if d.kind == .other then
    let j := (TaxKernel.K.«disposals».arr g.raw).toList.getD k Lean.Json.null
    ["immovableLease", "goodwill", "intellectualProperty", "foreignCurrency"].contains (TaxKernel.K.«kind».str j)
  else false

def exempt (d : Disposal) : Bool :=
  (immovable d && d.mainHome && d.heldMonths ≥ 60) || (immovable d && d.acquiredYear != 0 && d.acquiredYear < 2007)
/-- The taxable gain: immovable property the lower of the actual gain and 20 % of the proceeds (art. 8 (1)); other
capital the actual gain (art. 8 (2)). -/
def cgtBase (d : Disposal) : Int :=
  if immovable d then min (pos d.gain) (divR .down (2000 * pos d.proceeds) BP) else pos d.gain

def cgtSt : String := "Official GDT Prakas 1130 (31 December 2025), arts. 3(4), 5, 7-10, 18(1): direct capital transfers at 20% from 1 January 2026; Khmer PDF SHA256 e94fc47ac2b8cf217648cd85de9c7cf7b582a2b2de8bcb6dabc9b1767c8486e8; owners/KH/EXIT_AND_CGT_LAW.md"

def cgtF : Family :=
  { name := "1100 capital gains tax (Prakas 1130)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.disposals.zipIdx.filter fun (d, k) => inScope d && !immovable d && !exempt d && classifiedCapital g d k).map fun (d, k) =>
        charge .pit "Capital gains tax (20 %)" (pos d.gain) (fun _ => cgtBase d) (fun b => divR .down (2000 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := cgtSt ++
            (if [AssetKind.listedShares, .unlistedShares, .bonds].contains d.kind then
              "; Direct shares, bonds and securities are investment assets under art. 3(4)(c), effective under art. 18(1). Article 18(3) concerns indirect capital transfers, which are not computed. Full art. 10 share-base and retained-income adjustments are not computed."
             else "; Articles 5, 7-9 and 18(1): direct leases, goodwill, intellectual property and foreign currency; actual documented allowable costs. Asset classification and special cases remain partial."))) }

def cgtFamilies26 : List Family := [cgtF]

def cgtDisposalUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  ["Capital gains tax: Prakas 1130 arts. 3(4), 5, 7-10 and 18(1) cover direct transfers of investment assets, leases, goodwill, intellectual property and foreign currency from 1 January 2026. Ordinary private resident individuals with documented allowable costs are represented. Indirect transfers (art. 18(3)), residence/source and treaty exceptions, full share-base/retained-income adjustments, and self-assessment business distinctions are not fully computed."]
  ++ (if g.disposals.any (fun d => immovable d) then ["1100 capital gains tax on immovable property: Prakas 1130 art. 18 applies it to gains arising from 1 January 2027 (20 %; 80 % presumed deduction or actual costs): not taxed in 2026 (0 %), nothing charged for the immovable disposals of this line"] else [])
  ++ (g.disposals.zipIdx.filterMap fun (d, k) =>
    if inScope d && !immovable d && !classifiedCapital g d k then
      some s!"Capital gains disposal {k + 1} not computed: asset class is not established under Prakas1130 art3(4); declare listedShares, unlistedShares, bonds, immovableLease, goodwill, intellectualProperty or foreignCurrency. Generic other/business, ambiguous lease and unknown kind require classification; no exemption is inferred."
    else none)


/-- A household aggregate does not establish the statutory class, basis or event
facts in Prakas1130 arts3(4),7-10,18(1). It may overlap listed disposals; preserve
their calculation and diagnose the unresolved aggregate without another charge.
Held official source/conditions: owners/KH/CAPITAL_AGGREGATE_NOTE.md. -/
def cgtUnsupported26 (g : CanonGlobal) : List String :=
  cgtDisposalUnsupported26 g ++
    (if g.entity != .company && g.household.capitalGains != 0 then
      ["Capital gains aggregate not computed separately: capitalGains does not establish the asset classes, disposal dates, allowable costs or its relationship to listed disposals under Prakas1130 arts3(4),7-10,18(1). Supply classified disposal records; existing disposal charges are retained. No exemption, additional taxable amount or loss netting is inferred."]
     else [])


def gd (d : Disposal) : CanonGlobal := { id := "t", household := { id := "t" }, disposals := [d] }
-- immovable property: 0 % in 2026 (the Prakas example, land sold 800 m, cost 300 m, gives 32 m from 2027)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cgtF.run [] (gd { kind := .land, proceeds := 800000000, cost := 300000000 }) []).map (·.due) == []
#guard (cgtF.run [] (gd { kind := .realEstate, proceeds := 800000000, cost := 700000000 }) []).map (·.due) == []
#guard (cgtUnsupported26 (gd { kind := .land, proceeds := 800000000, cost := 300000000 })).length == 2
#guard (cgtUnsupported26 (gd { kind := .unlistedShares, proceeds := 800000000, cost := 300000000 })).length == 1
-- shares: actual gain only: 20 % x 500 m = 100 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cgtF.run [] (gd { kind := .unlistedShares, proceeds := 800000000, cost := 300000000 }) []).map (·.due) == [100000000]
-- a home, mainHome or not: nothing in 2026
#guard (cgtF.run [] (gd { kind := .home, proceeds := 800000000, cost := 300000000, mainHome := true, heldMonths := 59 }) []).map (·.due) == []
-- other capital, a bond: 20 % of the actual gain
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cgtF.run [] (gd { kind := .bonds, proceeds := 800000000, cost := 700000000 }) []).map (·.due) == [20000000]

end KhGlobal.Y2026
