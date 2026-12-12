import GdGlobal.Model
import GdGlobal.Y2026.Capital
import GdGlobal.Y2026.PitLine
import GdGlobal.Y2026.Social
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/gd.json. The generated budget-only absent labels for
OECD 4200/4300 were withdrawn: the official Ministry of Finance 2026 Budget
Statement (presented 1 December 2025, https://www.finance.gd/docs/2025/Budget_Speech_2026.pdf,
held owners/GD/SOURCES/GD_Budget_2026.pdf, SHA-256
629f98d5a27696948e7b8a4b4c54e64095e5349042f3894d33f4b01d82f48055)
describes selected reliefs but is not an exhaustive revenue-law index. No
operative 2026 provision establishing absence has been read. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gd_cfg.json`.

| 2025 family | 2026 |
|---|---|
| VAT | unknown (C, builder_query: electricity) | |
| PIT, others | unknown | |
-/

namespace GdGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (companies)" =>
    .same "Standing corporate rate28%: ITA Cap149 FifthSchedule/SRO25of2018 s1/3 effective1January2019. Withholding15% on listedThirdSchedulepayments, dividendsnotlisted; Act27of2015 s11/18. Later2026amending-indexcoverage not certified."
  | "2200 National Insurance employer" =>
    .replace GdGlobal.Y2026.Social.families
  | "1100 capital and other receipts (uncomputed)" =>
    .replace [GdGlobal.Y2026.capF26]
  | "4400 Property transfer tax (reviewer F2)" => .same "Cap. 257C ss. 2, 4-6 as amended by Act 23/2015: property-transfer charge requires citizenship, property class, market value, transfer kind, connectedness and exemption facts; generic property transfer input is uncomputed on this key"
  | "Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := GdGlobal.Property.absent,
    notes := ["GD 2026: kernel 2.10.0 dated model; family statuses in GdGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl", "GD 2026: OECD 4200 net-wealth and 4300 estate/gift tax status has not been established from the held law; treatment not computed"],
    keepUnsupported := false,
    /- Act 8/2016 s. 4 adds Cap. 149 s. 50(4A)-(4C) for qualifying investment
    interest and royalty payments. Official Act:
    https://laws.gov.gd/index.php/acts/842-act-no-8-of-2016-income-tax-amendment/download
    SHA-256 041894329334769e4f86dfe49f847a56d3fb1828841f209c81aad86fe6aa1a66.
    SRO 26/2016 s. 2 says it "shall come into force on the 1st day of May,
    2016"; official order:
    https://laws.gov.gd/index.php/s-r-o/252-sr-o-26-of-2016-income-tax-amendment-act-commencment-order/download
    SHA-256 7c67c4727dce03a0d9bb8f73158dc04a16f763e3dd65b946a97a8b4e39684c2d.
    The same conditions apply in 2026; qualifying investment, sector, cost,
    financing, related-party and recovery facts are not modelled.
    Act 27/2015 ss. 11, 18, Third Schedule para. 1(1)(d), also require stated
    technical-fee class and treaty/PE facts; see Corporate.technicalFeeDomesticEligible
    for official URLs, hashes and the original statutory words. -/
    unsupported := fun args g => GdGlobal.F2Property16.notes26 g ++ GdGlobal.Property.unsupported args g ++ (GdGlobal.Y2026.Social.notes26 g) ++ GdGlobal.Capital.unsupported args g ++ GdGlobal.Corporate.swissRoyaltyStatus g ++ GdGlobal.Corporate.swissBusinessProfitStatus g ++ GdGlobal.Corporate.serviceUnsupported g ++ GdGlobal.Corporate.waiverStatusUnsupported g }

def modelPreHome : GlobalModel := GdGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4400 Property transfer tax (reviewer F2)"]

def modelBase26 : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => !ch.event.startsWith "property transfer") | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.event.startsWith "property transfer") | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

/-- Property tax on a residential property (3 Dec 2026). Property Tax Act Cap. 257B (laws.gov.gd) s. 3 (1): the tax
is charged «at such rates as may be determined by the Minister by Order published in the Gazette ... on the taxable
value of every taxable property»; s. 7 (1): borne by the owner on 1 January; s. 14: «where a property is used
wholly or mainly as an owner occupied dwelling-house, a sum of one hundred thousand dollars shall be allowed as a
deduction from the taxable value of the building», where the owner occupies it for nine months or more of the
year. Property Tax Order, 2013 (S.R.O. No. 31 of 2013, laws.gov.gd, read 3 Dec 2026), Schedule: «Residential:
Land 0.2 %, Building 0.3 %»; no later rate order is in the published S.R.O. lists to 2026.
The land value is the asset's `landValue`; the building value is the rest of the asset's `assessed` (else market)
value. A `home` is the owner-occupied dwelling-house (deduction of 100,000 from the building value). Without
`landValue` the two rates cannot be applied and nothing is booked (listed). Other classes of the Schedule
(commercial, hotel, agriculture and others) are not computed. -/
def gdAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def gdPropertyTax (land building : Int) (ownerOccupied : Bool) : Int :=
  divR .down (2 * max 0 land + 3 * max 0 (building - (if ownerOccupied then 100000 else 0))) 1000

def propertyTax26 : Family :=
  { name := "4100 Property tax (residential land and building)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) then none else
        let land := TaxKernel.K.«landValue».int (gdAssetJson g i)
        if land ≤ 0 then none else
        let due := gdPropertyTax land (a.statutoryValue - land) (a.kind == .home)
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Property tax, residential" due (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Property Tax Act Cap. 257B ss. 3, 14; Property Tax Order, 2013 (S.R.O. 31 of 2013): residential land 0.2 %, building 0.3 %, less $100,000 of building value for an owner-occupied dwelling-house")) }

def propertyTaxNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && (g.assets.zipIdx.any fun (a, i) => (a.kind == .home || a.kind == .realEstate) && TaxKernel.K.«landValue».int (gdAssetJson g i) ≤ 0) then
    ["4100 Property tax: a residential property without landValue (the land part of the valuation) is not computed: land is taxed at 0.2 % and the building at 0.3 %"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gdPropertyTax 150000 350000 true == 1050
#guard gdPropertyTax 150000 350000 false == 1350

def gdPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

-- Property Transfer Tax Act Cap. 257C ss. 5(1)(d), 5(3) (amended by Act 23 of 2015, effective 14 August 2015):
-- non-citizen purchaser of land (non-gift) pays 10 % on market value exceeding XCD 20,000.
def gdNonCitizenTransferTax (marketValue : Int) : Int :=
  divR .down (10 * max 0 (marketValue - 20000)) 100

def propertyTransferTax26 : Family :=
  { name := "4400 Property transfer tax (non-citizen purchaser)", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !(p.kind == .home || p.kind == .realEstate) then none else
        if !TaxKernel.K.«gdNonCitizenPurchaser».bool (gdPurchaseJson g i) then none else
        let mv := if p.assessed > 0 then p.assessed else p.price
        let due := gdNonCitizenTransferTax mv
        if due ≤ 0 then none else
        some (flatCharge .transactions "Property transfer tax (non-citizen purchaser)" due
          (event := s!"purchase {i + 1}") (base := max 0 (mv - 20000))
          (statute := "Property Transfer Tax Act Cap. 257C ss. 4, 5(1)(d), 5(3) (Act 23 of 2015): non-citizen purchaser of land pays 10 % on market value exceeding $20,000")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gdNonCitizenTransferTax 500000 == 48000
#guard gdNonCitizenTransferTax 20000 == 0

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [propertyTax26, propertyTransferTax26],
    unsupported := fun args g => modelBase26.unsupported args g ++ propertyTaxNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GdGlobal.Y2026

namespace GdGlobal
open TaxKernel TaxKernel.Global

/-- GD with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end GdGlobal
