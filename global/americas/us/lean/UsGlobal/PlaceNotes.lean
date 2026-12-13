import TaxKernel.Global2.InputVocab
import UsGlobal.Place
import UsGlobal.UsState
/-!
# UsGlobal.PlaceNotes (L057, reviewer D11 2026-12-12)
The US place vocabulary, reported: a `region` text that no US rule reads is named in `assumedInputs` (it was silently
priced as no place). The vocabulary is every place text the US rules read off a `region` field: the USPS codes of
`UsState` (the engines take a two-letter region as the state), the places of `UsPlace` (D10) and its California
localities (`CA-…`, `US-CA-…`), the local places other US rules compare the text with (`usLocalPlaces`), the families
they test by prefix (`usPlacePrefixes`), and the NYC tax-class keys (`NYC`, `NYC:<class>`, `NYC:<class>:<borough>`).
`usLocalPlaces` and `usPlacePrefixes` are extracted from the rules by the build tools, and
agentD11/l057_textonly.py (section F) fails if a rule compares a region with a text outside them.
-/
namespace UsGlobal
open TaxKernel TaxKernel.Global Lean

/-- The local places US rules compare a `region` text with (besides state codes and `UsPlace`). -/
def usLocalPlaces : List String := ["CT-HARTFORD", "FL-Miami-Dade", "IL-CHICAGO", "IL-COOK", "MS-DeSoto", "NYC", "SC-Horry-100", "TN-Davidson-GSD", "TN-Davidson-USD", "US-NY-NYC", "VA-Fairfax-County"]

/-- The prefixes US rules test a `region` text with (each a family of local places). -/
def usPlacePrefixes : List String := ["CA-", "SC-", "SC-Horry", "TN-Davidson", "US-CA-", "VA-"]

/-- A region text some US rule reads: a USPS code, a `UsPlace` place, a listed local place or prefix family, an NYC
tax-class key. -/
def UsPlace.declaredText (r : String) : Bool :=
  (UsState.ofCode? r).isSome
  || !(UsPlace.ofText r matches .other _)
  || usLocalPlaces.contains r
  || usPlacePrefixes.any (fun p => r.startsWith p)
  || (r.splitOn ":").head? == some "NYC"

/-- What the notes name as the vocabulary. -/
def placeWhat : String :=
  "the US places (USPS state codes, UsPlace, usLocalPlaces, usPlacePrefixes, NYC tax-class keys)"

private def regionsIn (pre : String) (xs : Array Json) : List (String × String) :=
  xs.toList.zipIdx.filterMap fun (j, i) =>
    if TaxKernel.K.«region».has j then some (s!"{pre}[{i}].region", TaxKernel.K.«region».str j) else none

private def regionAt (path : String) (j : Json) : List (String × String) :=
  if TaxKernel.K.«region».has j then [(path, TaxKernel.K.«region».str j)] else []

/-- Every `region` text of the line the US rules read: the line's and the household's own, and those of the line's and
the household's assets, purchases, transfers and disposals, and the company's. -/
def usRegionPaths (g : CanonGlobal) : List (String × String) :=
  let h := g.household.raw
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | _ => Json.null
  regionAt "region" g.raw ++ regionAt "household.region" h ++ regionAt "company.region" co
  ++ regionsIn "assets" (TaxKernel.K.«assets».arr g.raw) ++ regionsIn "purchases" (TaxKernel.K.«purchases».arr g.raw)
  ++ regionsIn "transfers" (TaxKernel.K.«transfers».arr g.raw) ++ regionsIn "disposals" (TaxKernel.K.«disposals».arr g.raw)
  ++ regionsIn "household.assets" (TaxKernel.K.«assets».arr h) ++ regionsIn "household.purchases" (TaxKernel.K.«purchases».arr h)
  ++ regionsIn "household.transfers" (TaxKernel.K.«transfers».arr h)

/-- The notes: every region text of the line that no US rule reads. -/
def placeNotes (g : CanonGlobal) : List String :=
  (usRegionPaths g).filterMap fun (p, r) => vocabNote p placeWhat r (UsPlace.declaredText r)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **Every undeclared region is reported**: a non-empty region text at any of the line's region paths that no US rule
reads has its note in `placeNotes`. -/
theorem placeNotes_reported (g : CanonGlobal) (p r : String) (hm : (p, r) ∈ usRegionPaths g)
    (hd : UsPlace.declaredText r = false) (he : r.isEmpty = false) :
    ∃ n, vocabNote p placeWhat r false = some n ∧ n ∈ placeNotes g := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (vocabNote_reported p placeWhat r he)
  exact ⟨n, hn, List.mem_filterMap.mpr ⟨(p, r), hm, by simp [hd, hn]⟩⟩

-- provenance: regression (each place a US rule names is declared; other texts are not)
#guard (usLocalPlaces ++ ["CA", "US-CA", "CA-SM", "CA-Fresno", "US-CA-SD", "NJ", "DE", "WA", "WA-KING", "FL", "FL-Escambia",
  "FL-Miami-Dade", "NY", "TX", "DC", "PR", "SC-Horry-100", "SC-Charleston", "TN-Davidson-USD", "VA-Arlington", "NYC:2",
  "NYC:1:Manhattan", "NYC"]).all UsPlace.declaredText
#guard !(["ZZ", "Scotland", "ca", "London", "US-NY-ALB", "elsewhere"].any UsPlace.declaredText)

-- provenance: regression (an undeclared region is reported with its path, a declared one is not)
#guard placeNotes { (default : CanonGlobal) with raw := Json.mkObj [("assets", Json.arr #[Json.mkObj [("region", "ZZ")], Json.mkObj [("region", "NY")]])] }
  == ["assets[0].region \"ZZ\" is not in " ++ placeWhat ++ ": no rule of the model by that value meets it"]
#guard (placeNotes { (default : CanonGlobal) with raw := Json.mkObj [("region", "WA-KING"), ("company", Json.mkObj [("region", "CA-SF")])] }).isEmpty

end UsGlobal
