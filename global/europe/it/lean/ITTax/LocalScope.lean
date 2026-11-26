import TaxKernel

/-! Geographic scope of the existing Lazio regional and Roma Capitale municipal
income surcharges, 2025 and 2026. D.Lgs.446/1997 art.50(2),(5):
"fissata dalla regione in cui il contribuente ha la residenza";
"domicilio fiscale alla data del 1° gennaio dell'anno".
D.Lgs.360/1998 art.1(4): "alla provincia e al comune nel quale il contribuente
ha il domicilio fiscale alla data del 1° gennaio dell'anno".
Official dated versions, including January/November2026 regional paragraphs:
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1997-12-15;446~art50!vig=2026-11-26
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1998-09-28;360~art1!vig=2026-11-26
No rate changes. Existing region/municipality strings represent the applicable
January domicile, shared by the household. Missing both retains the published
Roma default; another stated place never receives a Lazio/Roma tariff.
Unrepresented locations produce an explicit incomplete-calculation note.
-/
namespace ITTax.LocalScope
open TaxKernel Lean

def place (j : Json) (key : String) : String :=
  ((j.getObjValAs? String key).toOption.getD "").trimAscii.toString.toLower

def isRoma (s : String) : Bool :=
  ["roma", "rome", "roma capitale", "lazio / roma capitale"].contains s

structure Scope where
  regional : Bool := true
  municipal : Bool := true
  deriving Inhabited

def select (year : Nat) (j : Json) : Scope :=
  if year != 2025 && year != 2026 then {} else
  let r := place j "region"
  let m := place j "municipality"
  if r == "" && m == "" then {} else
  let knownRegion := r == "" || r == "lazio" || isRoma r
  let conflict := (!knownRegion && isRoma m) || (isRoma r && m != "" && !isRoma m)
  if conflict then { regional := false, municipal := false } else
  { regional := r == "lazio" || isRoma r || (r == "" && isRoma m),
    municipal := knownRegion && (isRoma m || (m == "" && isRoma r)) }

def label (year : Nat) (j : Json) : String :=
  let s := select year j
  if s.regional && s.municipal then "Lazio / Roma Capitale"
  else if s.regional then "Lazio / municipal surcharge not computed"
  else "Regional and municipal surcharges not computed for stated domicile"

def notes (year : Nat) (j : Json) : List String :=
  let s := select year j
  if s.regional && s.municipal then [] else
  ["Local income surcharge calculation is incomplete: only Lazio regional and Roma Capitale municipal schedules are represented. The stated region/municipality is treated as the household's fiscal domicile on 1 January; other or inconsistent places receive no substituted tariff. A stated Lazio region alone supplies no municipality. Uncomputed amounts are not statutory exemptions; national income tax and represented charges remain applicable."]

end ITTax.LocalScope
