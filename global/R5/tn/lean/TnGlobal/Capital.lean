import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tunisia 2025: income tax on capital gains of individuals (1100: real property and company shares)

Source: Code de l'IRPP et de l'IS, DGELF edition 2025 (`law/code2025fr.txt`, the TN 1200 source), with its amendment
notes to LF 2025:
* art. 27-2 (LF 2023): the gain on the sale of shares in real-estate companies, built property and land is a property
  income; not for sales to the spouse, ascendants or descendants, expropriations, land-reserve sales, or **the first
  sale of a single dwelling of at most 1 000 m² at a price below 500 000 dinars**;
* art. 28-IV: the gain is the declared price less the cost of acquisition, gift or construction (land included),
  **raised by the justified outlays and by 10 % per year of holding**;
* art. 44-III-1: **15 %** when the sale is within five years of possession, **10 %** after five years; 10 % for
  inherited property whatever the holding;
* art. 33 (second paragraph) and 44-III-3 (LF 2023, for sales from 1/1/2023): share gains (net of the year's losses)
  **10 %** for shares listed on the BVMT sold before the end of the year following the year of acquisition and for
  other shares and interests sold after it; **15 %** for unlisted shares and interests sold before it.
Model (households): property (home, realEstate, land): gain = proceeds − cost × (1 + 10 % × full years held) −
costs; 15 % under 60 months held, else 10 %; a disposal flagged `mainHome` of kind home with proceeds below 500 000 is
exempt (taken as the first sale of the single dwelling). Shares: held under 12 months, listed 10 % / unlisted 15 %;
unlisted held 24 months or more 10 %; listed held 24 months or more exempt (Code IRPP-IS art. 38(17): BVMT-listed
shares acquired from 1.1.2011 sold after the end of the year following acquisition), 12-23 months undecided (the rule reads calendar years): listed. Interest, dividends
and rents stay with the 1.x model. Grade A (2025 code text read).
-/

namespace TnGlobal
open TaxKernel TaxKernel.Global R5Common

def tnYears (d : Disposal) : Int := ((d.heldMonths / 12 : Nat) : Int)

def tnPropertyGain (d : Disposal) : Int := pos (d.proceeds - d.cost - d.cost * tnYears d / 10 - d.costs)

def tnPropertyExempt (d : Disposal) : Bool := d.kind == .home && d.mainHome && d.proceeds < 500000

/-- Code IRPP-IS art. 44-III-1: 15 % within 5 years, 10 % after 5 years, and 10 % for inherited property
regardless of holding period (when disposal `acquiredBy == "inheritance"`). -/
def tnPropertyRate (inherited : Bool) (d : Disposal) : Int :=
  if inherited || d.heldMonths ≥ 60 then 1000 else 1500

def tnDispJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«disposals».arr g.raw).toList.getD i Lean.Json.null

/-- Code IRPP-IS art. 38(17) & art. 44-III-3: calendar-year test when `acquiredYear` (or `acquisitionDate` via
`CxxConcepts.acqAdjust`) and `saleYear` are known; pre-2011 BVMT-listed shares are exempt (art. 38(17));
sold on or before end of year following acquisition (`saleYear <= acquiredYear + 1`): 10 % listed / 15 % unlisted;
sold after (`saleYear > acquiredYear + 1`): exempt listed / 10 % unlisted. Falls back to `heldMonths` when unknown. -/
def tnShareRate (saleYear : Nat) (d : Disposal) : Option Int :=
  let listed := d.listed || d.kind == .listedShares
  if d.acquiredYear > 0 && saleYear > 0 then
    if listed && d.acquiredYear < 2011 then none
    else if saleYear ≤ d.acquiredYear + 1 then some (if listed then 1000 else 1500)
    else if listed then none else some 1000
  else if d.heldMonths < 12 then some (if listed then 1000 else 1500)
  else if d.heldMonths ≥ 24 then (if listed then none else some 1000)
  else none

/-- Art. 31 bis: the taxable gain on shares is the year's gains « après déduction de la moins-value résultant des
opérations susvisées »: the losses of the year's taxable share disposals are set against the gains in the order of the
records. Returns the remaining gain of disposal `i`. -/
def tnShareNetOf (g : CanonGlobal) (i : Nat) : Int :=
  let xs := g.disposals.zipIdx.filterMap fun (d, k) =>
    if d.kind.isShares then (tnShareRate g.year d).map fun _ => (k, d.proceeds - d.cost - d.costs) else none
  let loss := isum (xs.map fun (_, x) => pos (-x))
  let nets := (xs.foldl (fun (acc : List (Nat × Int) × Int) (k, x) =>
    if x <= 0 then acc else (acc.1 ++ [(k, x - min acc.2 x)], acc.2 - min acc.2 x)) ([], loss)).1
  ((nets.find? fun (k, _) => k == i).map (·.2)).getD 0

def capital : Family :=
  { name := "1100 IRPP: plus-values", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.disposals.zipIdx.filterMap fun (d, i) =>
        if d.kind.isRealEstate then
          if tnPropertyExempt d then none else
          let inh := TaxKernel.K.«acquiredBy».str (tnDispJson g i) == "inheritance"
          some (charge .pit "IRPP: plus-value immobilière" (pos (d.proceeds - d.cost)) (fun _ => tnPropertyGain d)
            (fun b => b * tnPropertyRate inh d / 10000) (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := if inh then "Code IRPP-IS art. 27-2, 28-IV (cost + 10 % a year), 44-III-1 (10 % inherited property regardless of holding)"
                        else "Code IRPP-IS art. 27-2, 28-IV (cost + 10 % a year), 44-III-1 (15 % within 5 years, 10 % after)"))
        else if d.kind.isShares then
          match tnShareRate g.year d with
          | some r =>
            some (charge .pit "IRPP: plus-value de cession de titres" (pos (d.proceeds - d.cost - d.costs)) (fun b => min (pos b) (tnShareNetOf g i))
              (fun b => b * r / 10000) (event := s!"disposal {i + 1}") (onDisposal := true)
              (statute := "Code IRPP-IS art. 31 bis (net of the year's losses), 33 (2nd paragraph), 38(17), 44-III-3 (10 % / 15 %, LF 2023)"))
          | none => none
        else none }

def capitalUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.disposals.any (·.kind.isRealEstate) then
    ["IRPP on property gains: sales to the spouse, ascendants or descendants are not told apart; inherited property takes 10 % when disposal acquiredBy is \"inheritance\"; the dwelling exemption taken for a mainHome sale below 500 000 dinars (first sale and the 1 000 m² limit assumed)"] else []) ++
  ((g.disposals.zipIdx.filter fun (d, _) => d.kind.isShares && d.acquiredYear == 0 && (tnShareRate g.year d).isNone && d.heldMonths < 24).map fun (_, i) =>
    s!"IRPP on share gains: disposal {i + 1} held 12-23 months without acquiredYear/acquisitionDate: whether it was sold before the end of the year after acquisition needs the dates (grade C)") ++
  (if g.disposals.any (·.kind.isShares) then ["IRPP on share gains: the year's losses on taxable share disposals are set against the gains in record order (art. 31 bis); losses carried from earlier years not read"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tnPropertyGain { kind := .realEstate, proceeds := 500000, cost := 300000, heldMonths := 36 } == 110000
#guard tnPropertyRate true { kind := .realEstate, proceeds := 500000, cost := 300000, heldMonths := 24 } == 1000
#guard tnPropertyRate false { kind := .realEstate, proceeds := 500000, cost := 300000, heldMonths := 24 } == 1500
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 6 } == some 1500
#guard tnShareRate 2025 { kind := .listedShares, proceeds := 100000, cost := 50000, heldMonths := 24 } == none
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2024 } == some 1500
#guard tnShareRate 2025 { kind := .listedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2024 } == some 1000
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2023 } == some 1000
#guard tnShareRate 2025 { kind := .listedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2023 } == none
#guard tnShareRate 2026 { kind := .unlistedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2025 } == some 1500
#guard tnShareRate 2026 { kind := .listedShares, proceeds := 100000, cost := 50000, heldMonths := 15, acquiredYear := 2024 } == none
#guard tnShareRate 2026 { kind := .listedShares, proceeds := 100000, cost := 50000, heldMonths := 6, acquiredYear := 2010 } == none

-- O3C literal pins: begin
-- provenance: statute (Code IRPP-IS art. 44-III-1: 15 % on property sold within 5 years (59 months), 10 % from 5 years (60 months))
#guard tnPropertyRate false { kind := .realEstate, proceeds := 1, cost := 0, heldMonths := 59 } == 1500
#guard tnPropertyRate false { kind := .realEstate, proceeds := 1, cost := 0, heldMonths := 60 } == 1000
-- provenance: statute (art. 38(17), 44-III-3: sale ≤ end of year after acquisition: 10 % listed / 15 % unlisted; later: exempt listed, 10 % unlisted; heldMonths fallback 12/24)
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 11 } == some 1500
#guard tnShareRate 2025 { kind := .listedShares, proceeds := 1, cost := 0, heldMonths := 11 } == some 1000
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 12 } == none
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 23 } == none
#guard tnShareRate 2025 { kind := .unlistedShares, proceeds := 1, cost := 0, heldMonths := 24 } == some 1000
#guard tnShareRate 2025 { kind := .listedShares, proceeds := 1, cost := 0, heldMonths := 24 } == none
-- O3C literal pins: end

end TnGlobal
