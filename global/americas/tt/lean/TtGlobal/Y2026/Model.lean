import TtGlobal.Model
import TaxKernel.Global2
import TtGlobal.Y2026.PitLine
import TtGlobal.Y2026.Social
import TtGlobal.Y2026.Capital
import TaxKernel.Keys

/-!
# Trinidad and Tobago: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: . Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tt_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (NIS 16.2 %, A; tax bands not re-read) | NIB 2026 |
| NIS employer | changed (16.2 %, A) | NIB 2026 |
| others | unknown | |
-/

namespace TtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 NIS employer (Table A9)" => .replace TtGlobal.Y2026.Social.families
  | "Value added tax" =>
    .same "Finance Act 2025 (No. 14) and 2026 (No. 16) (ttparliament.org PDFs) do not amend the VAT Act Chap. 75:06 (s. 7 12.5 %, Schedules); Acts 7-9 of 2025 and 18 of 2026 not seen (errata reviewer L5 tt 1, B)"
  | "1200 Corporation tax" =>
    .same "Finance Act 2025 (No. 14) and 2026 (No. 16) (ttparliament.org PDFs) do not amend CTA s. 3 (30 %), ITA s. 50 (1) (a) or the Third Schedule Part II (15 %; distributions 8 %, 3 % to a parent); Acts 7-9 of 2025 and 18 of 2026 not seen (errata reviewer L5 tt 3, 4, 5, B)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [TtGlobal.Y2026.capF26]
  | "4100 Property tax (residential) (reviewer F2)" => .replace [TtGlobal.F2Property8.family26]
  | "5121 Excise duties (alcohol, tobacco, petroleum) (reviewer F2)" => .replace [{ TtGlobal.F2Excise2.family26 with
      run := fun a g prev => (TtGlobal.F2Excise2.family26.run a g prev).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified: late2025 model amounts retained; Budget Statement13Oct2025 proposes doubled duties, but enacted Provisional Collection or tariff instrument not read. Finance Acts14/2025 and16/2026 examined, no matching duty-rate amendment identified." } }]
  | "5120 Insurance premium tax (reviewer K3)" => .same "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Grade B. Insurance premium tax 6 % on general insurance premiums (life, ship/aircraft, goods in transit, risks outside T&T and reinsurance excluded); hotel accommodation tax 10 % of the accommodation value; transaction tax 15 % on certain VAT-exempt financial services. 2025 grade C; parameters for both years. Gambling taxes (Gambling (Gaming and Betting) Control Act 2021) not read. Buildable only where the line has insurance-premium or hotel spending. (reviewer K3)"
  | "5120 Insurance premium tax and hotel accommodation tax (reviewer Y2)" => .replace [TtGlobal.Y2Vat11.family26]
  | "6000 Asset levy on commercial banks and insurance companies (reviewer K4)" => .replace [TtGlobal.K4Attr13.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "NIB schedule from 5.1.2026 (16.2 %, research/src/tt/NISContributions_20260105.pdf, official, A): employee NIS classes I-XVI 14.60 .. 169.50 a week; 2026-only copy TtGlobal/Y2026/Pit (build/b2/tt_patch26.py), copy check diff=0 before patching, 4 guards; ITA s. 18 allowance 90 000, 25 / 30 % bands and the health surcharge not re-read for 2026 (kept, C, flagged)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Grade B. (builder B13)" }, { oecd := .wealth, why := "PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Grade B. (builder B13)" }, { oecd := .propertyRecurrent, why := "Property Tax Act Chap. 76:04 repealed by the Finance Act, 2025 (Act No. 14 of 2025, assented 23.12.2025) s. 17, in force 1.1.2026 (s. 23 (1)); its Part XVII landlord business surcharge (2.5 / 3.5 % of gross quarterly rents) is a new tax, not modelled (builder 5)" }],
    notes := ["Trinidad and Tobago 2026: kernel 2.10.0 dated model; family statuses in TtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ["5121 carried forward, 2026 unverified: late2025 model amounts retained; Budget Statement13Oct2025 proposes doubled duties, but enacted Provisional Collection or tariff instrument not read. Finance Acts14/2025 and16/2026 examined, no matching duty-rate amendment identified. The annual2025 window-weighted amount compared with full2026 closingrate is not proof of a2026 enacted increase."] ++ TtGlobal.K4Attr13.notes26 g ++ TtGlobal.Y2Vat11.notes26 g ++ TtGlobal.K3Records11.notes26 g ++ TtGlobal.F2Excise2.notes26 g ++ TtGlobal.F2Property8.notes26 g ++ TtGlobal.Social.unsupported args g ++ capNotes26 g }

def modelPreHome : GlobalModel := TtGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100 Property tax (residential) (reviewer F2)"]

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

/-- Stamp duty on the conveyance of a dwelling (2 Dec 2026). Stamp Duty Act, Chap. 76:01, First Schedule,
«Conveyance or transfer on sale of any property» (Laws of Trinidad and Tobago, legalaffairs.gov.tt, updated to
31 December 2016, read 2 Dec 2026), item (2): «Where the property is, or includes, a dwelling-house and the
property is for use wholly or mainly for residential purposes, if application has been made to the Board ...
the duty is as follows: ... for every dollar of the first four hundred thousand dollars in excess of eight
hundred and fifty thousand dollars 3%; for every dollar of the next five hundred thousand dollars 5%; for every
dollar thereafter 7 1/2%». Item (1A), inserted by the Finance Act, 2018 (No. 19 of 2018) for «a first-time
home-owner» and amended by the Finance Act, 2020 (No. 30 of 2020, both read in the Gazette copies): 5 % «for every
dollar of the first two hundred and fifty thousand dollars in excess of two million dollars», 7 1/2 % thereafter.
The Finance Acts of 2022 and 2025 held do not touch these items. The duty is booked on the purchaser (s. 47B (2)
speaks of the purchaser; the Schedule names no payer). The application to the Board is taken as made. A first-time
home-owner is the purchase's `firstHome`. A purchase of land without a dwelling (item (3)) or of other property
(item (1)) is not computed and is listed. -/
def ttStampDwelling (v : Int) (first : Bool) : Int :=
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  if first then divR .down (50 * sl 2000000 2250000 + 75 * max 0 (v - 2250000)) 1000
  else divR .down (30 * sl 850000 1250000 + 50 * sl 1250000 1750000 + 75 * max 0 (v - 1750000)) 1000

def stampConveyance26 : Family :=
  { name := "4400 Stamp duty on the conveyance of a dwelling", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if p.kind != .home then none else
        let due := ttStampDwelling p.price p.firstHome
        if due ≤ 0 then none else
        some (flatCharge .transactions "Stamp duty, conveyance of a dwelling" due (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Stamp Duty Act Chap. 76:01 First Schedule, Conveyance on sale items (1A) and (2) (Finance Acts 2018 and 2020): nil to $850,000 (first-time home-owner $2,000,000), then 3 % / 5 % / 7.5 % by slice")) }

def stampConveyanceNotes26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && p.kind != .home) then
    ["4400 Stamp duty on a conveyance: a purchase of land or of property other than a dwelling (First Schedule items (1) and (3)) is not computed"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ttStampDwelling 1500000 false == 24500
#guard ttStampDwelling 2500000 true == 31250
#guard ttStampDwelling 2000000 true == 0

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [stampConveyance26],
    unsupported := fun args g => modelBase26.unsupported args g ++ stampConveyanceNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TtGlobal.Y2026

namespace TtGlobal
open TaxKernel TaxKernel.Global

/-- Trinidad and Tobago with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TtGlobal
