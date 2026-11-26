import CmGlobal.Model
import TaxKernel.Global2.MultiYear

/-! # Cameroon 2026: taxe sur la propriete fonciere (CGI art. C 53 as set by the loi de finances 2026)

(DGI circular on the LF 2026): 0,1 % stays the common rate; where a
taxpayer holds property worth over FCFA 500 million in total, 0,2 % on the slice 500 million - 1 billion and 0,3 %
above 1 billion. Reading: the household is the taxpayer; the slices apply to the cumulative declared value
of its land and buildings, each asset taking its slices in the order the entity lists them (the total equals the
schedule on the total value). Rounded down to the franc on each asset. -/

namespace CmGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- The schedule on the cumulative value: 10 / 20 / 30 basis points. -/
def tf26 (v : Int) : Int :=
  divR .down (10 * min (pos v) 500000000 + 20 * pos (min v 1000000000 - 500000000) + 30 * pos (v - 1000000000)) BP

def foncierStatute26 : String :=
  "CGI art. C 53 as amended by the loi de finances 2026 (DGI circular): 0,1 %; 0,2 % on the cumulative value 500 M - 1 000 M F; 0,3 % above 1 000 M F"

def foncierKinds : List AssetKind := [.home, .realEstate, .land]

def foncier26 : Family :=
  { CmGlobal.foncier with
    run := fun _ g _ =>
      let xs := g.assets.zipIdx.filter (fun (a, _) => foncierKinds.contains a.kind)
      let rec go (cum : Int) : List (Asset × Nat) → List Charge
        | [] => []
        | (a, i) :: rest =>
          let v := pos a.statutoryValue
          charge .propertyRecurrent (String.join ((CmGlobal.foncier.name.toList.drop 5).map toString)) a.statutoryValue id
              (fun x => tf26 (cum + pos x) - tf26 cum)
              (event := s!"asset {i + 1}") (level := .local) (statute := foncierStatute26) :: go (cum + v) rest
      go 0 xs }

def families26 : List Family := [foncier26]

def gOne (v : Int) : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := v }] }
def gTwo : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 400000000 }, { kind := .vehicle, value := 900000000 }, { kind := .land, value := 700000000 }] }
-- below 500 M: 0,1 % in both years
#guard ((foncier26.run [] (gOne 1000000) []).map (·.due)) == [1000]
#guard ((CmGlobal.foncier.run [] (gOne 1000000) []).map (·.due)) == [1000]
-- 800 M: 500 000 + 0,2 % x 300 M = 1 100 000 (2025: 800 000)
#guard ((foncier26.run [] (gOne 800000000) []).map (·.due)) == [1100000]
#guard ((CmGlobal.foncier.run [] (gOne 800000000) []).map (·.due)) == [800000]
-- 1 200 M: 500 000 + 1 000 000 + 0,3 % x 200 M = 2 100 000
#guard ((foncier26.run [] (gOne 1200000000) []).map (·.due)) == [2100000]
-- the 500 M threshold on both sides
#guard ((foncier26.run [] (gOne 500000000) []).map (·.due)) == [500000]
#guard ((foncier26.run [] (gOne 500010000) []).map (·.due)) == [500020]
-- two properties (the vehicle is not land or a building): 400 000; then 100 M at 0,1 % + 500 M at 0,2 % + 100 M at 0,3 % = 1 400 000
#guard ((foncier26.run [] gTwo []).map (·.due)) == [400000, 1400000]
#guard foncier26.name == CmGlobal.foncier.name

end CmGlobal.Y2026
