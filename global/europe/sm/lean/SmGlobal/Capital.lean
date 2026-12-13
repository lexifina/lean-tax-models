import SmGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SM 2025 and 2026: plusvalenze patrimoniali (IGR art. 41, separate taxation art. 13), reviewer G1 (2026-11-23)

Source: Legge 166/2013 (IGR), san-marino-law (testo coordinato aggiornato al 2025-12-22), read by reviewer G1; rates read by
reviewer R19 (research sm.json entry 0, grade A).
* art. 13 c. 1 b): the plusvalenze patrimoniali of art. 41 are taxed separately; c. 2 b) "lettere b) e o): 10 per cento"
  (Legge 12.11.2025 n. 141 art. 4, from the 2026 tax period); to 31.12.2025 the art. 148 c. 8 transitional wording gives
  "lettera b): 8%".
* art. 41 c. 1: a) land and buildings held for not more than five years, exempt when the taxpayer's main home for most of
  the holding or received by inheritance; b) shares and other participations; c) financial instruments (Allegato 2 of
  Legge 165/2005); c bis) investment precious metals; d) businesses; d-bis) rezoned land; d ter) crypto-assets.
* c. 3: the gain is the consideration (or the normal value if higher) less the purchase price or construction cost plus
  every other cost of the asset; c. 6: gains on b), c), d ter) are netted with losses of the same year, a negative balance
  is not carried forward.
Modelled: real estate (home, realEstate, land) sold no later than the fifth acquisition anniversary (or held at most
60 stated months when no acquisition date is given), not a main home and not received by inheritance;
shares, bonds and businesses;
`proceeds - cost - costs` as the gain; shares and bonds netted by taxpayer within the year (never below zero), each real-estate and
business gain on its own. Under c. 8, the donor's holding is added to the recipient's. A gifted immovable is not
computed without it unless the recipient alone already exceeds five years or the main-home exclusion applies.
Listed, not applied: the normal value when above the price, lease history, precious metals, crypto-assets and rezoned
land (kind `other`). Other real-estate disposals with missing or invalid holding are not computed unless excluded.
-/

namespace SmGlobal.Capital
open Lean TaxKernel TaxKernel.Global

def name : String := "Imposta sulle plusvalenze patrimoniali (IGR art. 41, art. 13)"
def statute25 : String := "Legge 166/2013 (IGR) art. 41 c. 1 a), b), c), d), c. 3, c. 6; art. 13 c. 1 b) at 8 % (art. 148 c. 8, in force to 31.12.2025)"
def statute26 : String := "Legge 166/2013 (IGR) art. 41 c. 1 a), b), c), d), c. 3, c. 6; art. 13 c. 2 b) 10 % as replaced by Legge 12.11.2025 n. 141 art. 4 (from the 2026 tax period)"

/-- art. 41 c. 1 a): land and buildings held for not more than five years, not the main home. -/
def realEstateTaxed (d : Disposal) : Bool := d.kind.isRealEstate && decide (d.heldMonths ≤ 60) && !d.mainHome
/-- art. 41 c. 1 b), c): shares and financial instruments (netted within the year, c. 6). -/
def financial (d : Disposal) : Bool := d.kind.isShares || d.kind == .bonds
def inScope (d : Disposal) : Bool := realEstateTaxed d || financial d || d.kind == .business

def gainsInScope (ds : List Disposal) : Int :=
  let securities := ds.filter financial
  let sellers := (securities.map (·.person)).eraseDups
  isum (sellers.map fun seller =>
    pos (isum ((securities.filter fun sale => sale.person == seller).map (·.gain))))
  + isum (((ds.filter fun sale => !financial sale)).map fun sale => pos sale.gain)

def gains (ds : List Disposal) : Int := gainsInScope (ds.filter inScope)

def tax (rateBp x : Int) : Int := divR .down (rateBp * pos x) BP

def calendarDay? (text : String) : Option (Nat × Nat × Nat) := do
  let _ ← dateKey? text
  let (year, month, day) ← isoYmd? text
  if year == 0 then none else some (year, month, day)

def reportedSaleDate (record : Json) (g : CanonGlobal) : Option String :=
  match record.getObjVal? TaxKernel.K.«date».name with
  | .error _ | .ok .null =>
    match g.raw.getObjVal? TaxKernel.K.«date».name with
    | .error _ | .ok .null => none
    | .ok (.str value) => some value
    | _ => some ""
  | .ok (.str value) => some value
  | _ => some ""

private def giftOrigin (entry : Option Json) : Bool :=
  entry.any fun record =>
    let origin := TaxKernel.K.«acquiredBy».str record
    origin == "gift" || origin == "spouseGift"

private def recipientHoldingWithinLimit? (sale : Disposal) (entry : Option Json) (g : CanonGlobal) : Option Bool :=
  match entry with
  | none => some (decide (sale.heldMonths ≤ 60))
  | some record =>
    let acquiredField := match record.getObjVal? TaxKernel.K.«acquisitionDate».name with
      | .error _ | .ok .null => record.getObjVal? TaxKernel.K.«acquired».name
      | field => field
    match acquiredField with
    | .error _ | .ok .null => (record.getObjValAs? Nat "heldMonths").toOption.map (fun months => decide (months ≤ 60))
    | .ok (.str acquired) => do
      let (year, month, day) ← calendarDay? acquired
      match reportedSaleDate record g with
      | none => some (decide (sale.heldMonths ≤ 60))
      | some date => do
        let (soldYear, soldMonth, soldDay) ← calendarDay? date
        let sold := dayOrd soldYear soldMonth soldDay
        if sold < dayOrd year month day then none
        else some (decide (sold ≤ dayOrd (year + 5) month day))
    | _ => none

def taxableHolding? (sale : Disposal) (entry : Option Json) (g : CanonGlobal) : Option Bool :=
  if sale.mainHome || entry.any (fun record => TaxKernel.K.«acquiredBy».str record == "inheritance") then some false else
  let recipient := recipientHoldingWithinLimit? sale entry g
  if giftOrigin entry && recipient != some false then none else recipient

def charges (rateBp : Int) (statute : String) (g : CanonGlobal) : List Charge :=
  let entries := TaxKernel.K.«disposals».arr g.raw
  let taxableSales := (g.disposals.zipIdx.filter fun (sale, index) =>
    if sale.kind.isRealEstate then (taxableHolding? sale entries[index]? g).getD false
    else inScope sale).map Prod.fst
  if g.entity == .company || taxableSales.isEmpty then [] else
  [charge .pit name (isum (taxableSales.map (·.gain))) (fun _ => gainsInScope taxableSales) (tax rateBp)
     (event := "disposals") (onDisposal := true) (statute := statute)]

def familyName : String := "1100 Plusvalenze patrimoniali (IGR art. 41; reviewer G1)"

set_option linter.unusedVariables false in
def familyAt (rateBp : Int) (statute : String) : Family :=
  { name := familyName, covers := [], run := fun args g prev => charges rateBp statute g }

def families : List Family := [familyAt 800 statute25]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let entries := TaxKernel.K.«disposals».arr g.raw
  let uncertain := g.disposals.zipIdx.filterMap fun (sale, index) =>
    let entry := entries[index]?
    if sale.kind.isRealEstate && (taxableHolding? sale entry g).isNone then some (giftOrigin entry) else none
  (if g.entity == .household && g.disposals.any (fun d => d.kind.isRealEstate) then
    ["1100 " ++ name ++ ": normal value (if above the price) is not an input"] else [])
  ++ (if g.entity == .household && uncertain.contains false then
    ["1100 " ++ name ++ ": real-estate disposal not computed: holding period absent or unreadable (heldMonths or acquisition and sale dates)"] else [])
  ++ (if g.entity == .household && uncertain.contains true then
    ["1100 " ++ name ++ ": gifted real-estate disposal not computed: combined donor and recipient holding is not known"] else [])
  ++ (if g.entity == .household && g.disposals.any (fun d => d.kind == .other) then
    ["1100 " ++ name ++ ": precious metals, crypto-assets and rezoned land (kind other) not computed"] else [])

-- 2025: 8 %; 2026: 10 % (the year boundary on the same gain)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 800 100000 == 8000
#guard tax 1000 100000 == 10000
-- c. 6: shares netted within the year (a loss offsets), never below zero; real estate on its own
#guard gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .bonds, proceeds := 50000, cost := 80000 }] == 70000
#guard gains [{ kind := .listedShares, proceeds := 100000, cost := 200000 }, { kind := .realEstate, proceeds := 500000, cost := 400000, heldMonths := 36 }] == 100000
-- c. 1 a): held more than five years, or the main home: exempt
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gains [{ kind := .home, proceeds := 500000, cost := 400000, heldMonths := 61 }] == 0
#guard gains [{ kind := .home, proceeds := 500000, cost := 400000, heldMonths := 12, mainHome := true }] == 0
#guard gains [{ kind := .land, proceeds := 500000, cost := 400000, heldMonths := 60 }] == 100000
#guard gains [{ kind := .deposits, proceeds := 500000, cost := 400000 }] == 0
#guard (charges 800 statute25 { id := "h", household := { id := "h" }, disposals := [{ kind := .unlistedShares, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [32000]
#guard (charges 1000 statute26 { id := "h", household := { id := "h" }, disposals := [{ kind := .unlistedShares, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [40000]
#guard (charges 800 statute25 { id := "h", household := { id := "h" } }).length == 0

end SmGlobal.Capital
