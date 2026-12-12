import BtGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bhutan 2026: excise tax (5121; specific-amount dates partly computed)

Excise Tax Act of Bhutan 2025 (drc.gov.bt, archived asiapac/bt/law/bt_excise_tax_act_2025.pdf), s. 2: in force 1 January
2026; s. 5 repeals the earlier green-tax provisions; GST Act Schedule X ends sales tax from the start date. Section 53: the rates of
column (5) of Schedule 1, a sum per unit of column (4) or a percentage of the value; s. 58: the value of imported goods with
ad valorem rates is the FOB value. Schedule 1: beer, wine, cider and spirits (2203-2208) Nu.1200 per litre of pure alcohol
content; cigarettes containing tobacco (2402.20.00) Nu.10 per stick. Those specific
amounts, classified fuel and five exact non-alcoholic beverage classes are computed
below within their stated date and assessment scope. Six exact heading 2404 percentage classes are computed from the same assessment
bases. Three exact tobacco count classes are computed for January-June 2026;
nine exact net-weight classes are computed for that period when the result is whole BTN.
Other count/mass classes and fractional-BTN results remain uncomputed. See owners/BT/TOBACCO_COUNT_2026.md and TOBACCO_MASS_2026.md. Source and beverage conditions: owners/BT/BEVERAGE_EXCISE_2026.md.
Domestic petrol and classified HSD use supplied ex-factory value; exact gas oils
have a zero rate. Ordinary imported positive-rate assessments use whole-BTN
btExciseFobValue for the complete line under s.58(2) and Rules106-107; generic
customsValue is not substituted. Special excise treatments are reported unpriced.
Passenger-vehicle Schedule 1 codes 8703 use supplied assessable FOB or ex-factory
value; other vehicle families and transfer/import GST remain outside this excise
component. Eighteen HS8702/8704 percentage classes also use these assessment
bases where the result is whole BTN. Sources and conditions: owners/BT/VEHICLE_EXCISE_2026.md
and owners/BT/TRANSPORT_EXCISE_2026.md.
Specific-rate alcohol/cigarette calculations use only valid dates in January-June 2026; section 55 says
"shall be adjusted on 1 July 2026" and section 57 requires publication of "the adjusted amount".
That publication remains unread. Later or undated specific-rate lines are uncomputed, not exempt;
no annual allocation is invented. Source, date convention and conditions: owners/BT/EXCISE_DATES_2026.md.
-/

namespace BtGlobal.Y2026
open TaxKernel TaxKernel.Global

def exciseRules26 : List ExciseRule :=
  [{ good := .beer, name := "Excise tax (beer)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2203.00.00: Nu.1200 per litre of pure alcohol content" },
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2204-2206: Nu.1200 per litre of pure alcohol content" },
   { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2207-2208: Nu.1200 per litre of pure alcohol content" },
   { good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 10, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2402.20.00 cigarettes containing tobacco: Nu.10 per stick" }]

/-! Ordinary domestic and imported fuel assessments use separate valuation bases.
Excise Tax Act 2025 ss.2,50,53,58 and Schedule 1: motor spirit 2710.12.10 and
HSD 2710.19.15 "5%"; gas oils 2710.19.18 "0%". Rules 2026 rr.112-114 use the
ex-factory price, excluding later distribution costs and supply taxes. Official
Act SHA256 e4658d4a43654b929116542128f256be5033fef2fff90c2a79871a3fed49ef75;
Rules SHA256 b9ef075e7668f45b4a78e0fda40f59c591efbc1a6d2e3eadda966f5b05883af0.
Act s.58(2): "based on the FOB (Free on Board) value of the goods"; Rule106(2):
"the FOB value of the goods, as evidenced by declared value". A supplied
btExciseFobValue is the final assessable value of the complete line in whole BTN,
including required adjustments; no CIF conversion or currency conversion is inferred.
Full URLs, conditions and original quotations: owners/BT/IMPORT_FOB_2026.md
and owners/BT/FUEL_2026.md. -/
/-- Empty means the whole rule year; explicit dates must be actual dates in 2026. -/
def fuelDate26 (date : String) : Bool :=
  if date == "" then true else
  match date.splitOn "-" with
  | ["2026", month, day] =>
    match month.toNat?, day.toNat? with
    | some m, some d =>
      month.length == 2 && day.length == 2 && decide (1 ≤ m ∧ m ≤ 12) &&
        decide (1 ≤ d ∧ d ≤ ([31,28,31,30,31,30,31,31,30,31,30,31] : List Nat).getD (m - 1) 0)
    | _, _ => false
  | _ => false

def fuelOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  if s.good != .petrol && s.good != .diesel then .none else
  if !fuelDate26 x.date then
    .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str s) => s
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  let hs := hsDigits c.hsRaw
  let rate : Option Int :=
    if s.good == .petrol && (hs == "" || hs == "27101210") then some 500
    else if s.good == .diesel && hs == "27101915" then some 500
    else if s.good == .diesel && hs == "27101918" then some 0
    else none
  match rate with
  | none => .unknown "fuel classification not represented: petrol 27101210; diesel needs exact HSD 27101915 or gas oils 27101918"
  | some bp =>
    if bp == 0 then .due 0 0 "Excise Tax Act 2025 Schedule 1, 2710.19.18 gas oils: 0%; tax independent of value/origin, base not valued" else
    match readOrigin g j s with
    | .flag false =>
      if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
      .due v.exFactoryValue (divR .down (bp * v.exFactoryValue) BP)
        ("Excise Tax Act 2025 ss.2,50,53,58(1), Schedule 1 " ++
          (if hs == "" then "2710.12.10" else hs) ++
          "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
    | .flag true =>
      let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
      if fob < 0 then
        .unknown "imported fuel requires FOB valuation under s.58(2); generic customsValue is insufficient" else
      .due fob (divR .down (bp * fob) BP)
        ("Excise Tax Act 2025 ss.2,50,53,58(2),60,200(15), Schedule 1 " ++
          (if hs == "" then "2710.12.10" else hs) ++
          "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
    | _ => .unknown "fuel origin is missing or invalid (imported or localGoods)"

def fuelCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match fuelOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified fuel" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def fuelNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match fuelOutcome26 g s x c v j with
    | .unknown why => some s!"5121 domestic fuel: line {i + 1}: {why}; not computed"
    | _ => none


/-- Scope of the read specific amounts, without extrapolation or annual proration. -/
def specificDateNote26 (s : Spend) (x : SpendX) : Option String :=
  if !([Good.beer, Good.wine, Good.spirits, Good.cigarettes].contains s.good) then none else
  if x.date == "" then
    some "undated specific-rate line spans the July adjustment; the published amount under ss.55-57 is unread" else
  if !fuelDate26 x.date then
    some "specific-rate date is invalid or outside the 2026 rule year" else
  if (startDay 2026 x.date) < (startDay 2026 "2026-07-01") then none else
    some "specific-rate amount from 1 July 2026 is unread; the publication required by ss.55-57 is not available in the model"

def specificCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if (specificDateNote26 s x).isSome then [] else
      ((exciseRules26.filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)).filter (0 < ·.base)

def specificNotes26 (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    (specificDateNote26 s x).map fun why =>
      s!"5121 specific excise: line {i + 1}: {why}; not computed, not a finding of exemption"

/-- Passenger-vehicle classes read from Schedule 1, printed pages 73-75.
Full operative descriptions, percentages and conditions: owners/BT/VEHICLE_EXCISE_2026.md.
Exact HS classification is a supplied fact; engine capacity alone is insufficient. -/
def passengerRate26 (hs : String) : Option Int :=
  ([ ("87031010", 0), ("87031020", 2300), ("87031090", 6300),
     ("87032100", 3600), ("87032210", 3600), ("87032290", 5400),
     ("87032310", 5900), ("87032340", 6800), ("87032400", 7700),
     ("87033100", 5400), ("87033210", 6300), ("87033220", 7700),
     ("87033310", 8100), ("87033320", 9000),
     ("87034010", 500), ("87034020", 500), ("87034030", 900),
     ("87034040", 1400), ("87034050", 1800),
     ("87035010", 500), ("87035020", 500), ("87035030", 900),
     ("87035040", 1400), ("87035050", 1800),
     ("87036010", 500), ("87036020", 500), ("87036030", 900),
     ("87036040", 1400), ("87036050", 1800),
     ("87037010", 500), ("87037020", 500), ("87037030", 900),
     ("87037040", 1400), ("87037050", 1800),
     ("87038000", 0), ("87039000", 6300)] : List (String × Int)).lookup hs

def passengerOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  let hs := hsDigits c.hsRaw
  let numeric := String.ofList (c.hsRaw.toList.filter Char.isDigit)
  if !(numeric.startsWith "8703") then .none else
  if !hs.toList.all Char.isDigit then .unknown "passenger-vehicle HS has invalid characters" else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "passenger-vehicle HS contains invalid characters" else
  if s.good != .other then .unknown "passenger-vehicle HS conflicts with the supplied consumption category" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  match passengerRate26 hs with
  | none => .unknown "passenger-vehicle tariff class is not represented; exact Schedule 1 code required"
  | some bp =>
    let law := "Excise Tax Act 2025 ss.2,50,53,58,60, Schedule 1 " ++ hs
    if bp == 0 then .due 0 0 (law ++ ": 0%; base not valued") else
    match readOrigin g j s with
    | .flag true =>
      let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
      if fob < 0 then .unknown "imported vehicle requires resolved whole-BTN btExciseFobValue under s.58(2)" else
      .due fob (divR .down (bp * fob) BP)
        (law ++ "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
    | .flag false =>
      if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
      .due v.exFactoryValue (divR .down (bp * v.exFactoryValue) BP)
        (law ++ "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
    | _ => .unknown "vehicle origin is missing or invalid (imported or localGoods)"

def passengerCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match passengerOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified passenger vehicles" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def passengerNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match passengerOutcome26 g s x c v j with
    | .unknown why => some s!"5121 passenger vehicle: line {i + 1}: {why}; not computed"
    | _ => none

/-- Schedule 1, printed pages 68-69: aerated sweetened/flavoured waters 27%;
non-alcoholic beer, energy drinks and the residual class 50%; ice coffee 0%.
Exact descriptions, sources, assessment conditions and both years:
owners/BT/BEVERAGE_EXCISE_2026.md. -/
def beverageRate26 (hs : String) : Option Int :=
  ([ ("22021020", 2700), ("22029100", 5000), ("22029910", 0),
     ("22029920", 5000), ("22029990", 5000)] : List (String × Int)).lookup hs

def beverageOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  let hs := hsDigits c.hsRaw
  let numeric := String.ofList (c.hsRaw.toList.filter Char.isDigit)
  if s.good != .nonAlcoholic && !(numeric.startsWith "2202") then .none else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "beverage HS contains invalid characters" else
  if s.good != .nonAlcoholic && s.good != .other then
    .unknown "non-alcoholic beverage HS conflicts with the supplied consumption category" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  match beverageRate26 hs with
  | none => .unknown "non-alcoholic beverage tariff class is not represented; exact Schedule 1 code required"
  | some bp =>
    let law := "Excise Tax Act 2025 ss.2,50,53,58,60, Schedule 1 " ++ hs
    if bp == 0 then .due 0 0 (law ++ ": 0%; base not valued") else
    match readOrigin g j s with
    | .flag true =>
      let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
      if fob < 0 then .unknown "imported beverage requires resolved whole-BTN btExciseFobValue under s.58(2)" else
      .due fob (divR .down (bp * fob) BP)
        (law ++ "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
    | .flag false =>
      if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
      .due v.exFactoryValue (divR .down (bp * v.exFactoryValue) BP)
        (law ++ "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
    | _ => .unknown "beverage origin is missing or invalid (imported or localGoods)"

def beverageCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match beverageOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified non-alcoholic beverages" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def beverageNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match beverageOutcome26 g s x c v j with
    | .unknown why => some s!"5121 beverage excise: line {i + 1}: {why}; not computed"
    | _ => none

/-- Exact heading 2404 percentages from Schedule 1, printed pages 70-71.
Products intended for inhalation without combustion: three 100% classes;
other oral/transdermal/residual classes: three 0% classes. Source and conditions:
owners/BT/NICOTINE_EXCISE_2026.md. These are not per-kilogram amounts. -/
def nicotineRate26 (hs : String) : Option Int :=
  ([ ("24041100", 10000), ("24041200", 10000), ("24041900", 10000),
     ("24049100", 0), ("24049200", 0), ("24049900", 0)] : List (String × Int)).lookup hs

def nicotineOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  let hs := hsDigits c.hsRaw
  let numeric := String.ofList (c.hsRaw.toList.filter Char.isDigit)
  if !(numeric.startsWith "2404") then .none else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "nicotine HS contains invalid characters" else
  if s.good != .tobaccoOther && s.good != .other then
    .unknown "heading 2404 product HS conflicts with the supplied consumption category" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  match nicotineRate26 hs with
  | none => .unknown "heading 2404 product tariff class is not represented; exact Schedule 1 code required"
  | some bp =>
    let law := "Excise Tax Act 2025 ss.2,50,53,58,60, Schedule 1 " ++ hs
    if bp == 0 then .due 0 0 (law ++ ": 0%; base not valued") else
    match readOrigin g j s with
    | .flag true =>
      let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
      if fob < 0 then .unknown "imported heading 2404 product requires resolved whole-BTN btExciseFobValue under s.58(2)" else
      .due fob (divR .down (bp * fob) BP)
        (law ++ "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
    | .flag false =>
      if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
      .due v.exFactoryValue (divR .down (bp * v.exFactoryValue) BP)
        (law ++ "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
    | _ => .unknown "product origin is missing or invalid (imported or localGoods)"

def nicotineCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match nicotineOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified heading 2404 products" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def nicotineNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match nicotineOutcome26 g s x c v j with
    | .unknown why => some s!"5121 nicotine excise: line {i + 1}: {why}; not computed"
    | _ => none

/-- Three exact number-of-sticks rows, Schedule 1 pages 70-71: cigars 40 BTN,
other 2402.90.00 and Biri 10 BTN per stick. Rules 103-104 require actual sticks.
Only January-June 2026 amounts are read; ss.55-57 require July adjustment.
Full original quotes, sources and conditions: owners/BT/TOBACCO_COUNT_2026.md. -/
def tobaccoCountRate26 (hs : String) : Option Int :=
  ([ ("24021000", 40), ("24029000", 10), ("24031920", 10)] : List (String × Int)).lookup hs

def tobaccoCountClaim26 (raw : String) : Bool :=
  (tobaccoCountRate26 (String.ofList (raw.toList.filter Char.isDigit))).isSome

def tobaccoCountOutcome26 (s : Spend) (x : SpendX) (c : CustomsX)
    (j : Lean.Json) : CustomsOutcome :=
  if !tobaccoCountClaim26 c.hsRaw then .none else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "count-class HS contains invalid characters" else
  if s.good != .tobaccoOther && s.good != .other then
    .unknown "count-class tobacco HS conflicts with the supplied consumption category" else
  if x.date == "" then
    .unknown "specific-rate assessment date is missing; the July indexed amount is unread" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  if (startDay 2026 x.date) >= (startDay 2026 "2026-07-01") then
    .unknown "specific-rate amount from 1 July 2026 is unread under ss.55-57" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  let q := ((j.getObjVal? TaxKernel.K.«quantity».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
  if q < 0 then .unknown "quantity is missing or invalid; explicit nonnegative whole-stick count required" else
  if q % 1000 != 0 then
    .unknown "quantity must encode a whole number of sticks in thousandths" else
  match tobaccoCountRate26 (hsDigits c.hsRaw) with
  | none => .unknown "count-class tobacco tariff code is not represented"
  | some rate => .due q ((q / 1000) * rate)
      ("Excise Tax Act 2025 ss.2,50,52,53(2),55-57, Schedule 1 " ++ hsDigits c.hsRaw ++
       s!"; Rules 2026 rr.103-104: Nu.{rate} per stick; base is stick-thousandths; ordinary home-consumption release, January-June 2026")

def tobaccoCountCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, _), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match tobaccoCountOutcome26 s x c j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified tobacco sticks" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def tobaccoCountNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, _), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match tobaccoCountOutcome26 s x c j with
    | .unknown why => some s!"5121 tobacco count excise: line {i + 1}: {why}; not computed"
    | _ => none

/-- Nine exact net-kilogram rows from Schedule 1 pages 70-71.
Rules 103-104 require net weight. Fractional BTN results remain uncomputed.
Only January-June 2026 amounts are read; ss.55-57 require July adjustment.
Full original quotes, sources and conditions: owners/BT/TOBACCO_MASS_2026.md. -/
def tobaccoMassRate26 (hs : String) : Option Int :=
  ([ ("24031100", 10000), ("24031910", 10000), ("24031990", 10000),
     ("24039100", 1500), ("24039910", 1500), ("24039920", 1500),
     ("24039930", 1500), ("24039940", 1500), ("24039990", 10000)] : List (String × Int)).lookup hs

def tobaccoMassClaim26 (raw : String) : Bool :=
  (tobaccoMassRate26 (String.ofList (raw.toList.filter Char.isDigit))).isSome

def tobaccoMassOutcome26 (s : Spend) (x : SpendX) (c : CustomsX)
    (j : Lean.Json) : CustomsOutcome :=
  if !tobaccoMassClaim26 c.hsRaw then .none else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "mass-class HS contains invalid characters" else
  if s.good != .tobaccoOther && s.good != .other then
    .unknown "mass-class tobacco HS conflicts with the supplied consumption category" else
  if x.date == "" then
    .unknown "specific-rate assessment date is missing; the July indexed amount is unread" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  if (startDay 2026 x.date) >= (startDay 2026 "2026-07-01") then
    .unknown "specific-rate amount from 1 July 2026 is unread under ss.55-57" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  let q := ((j.getObjVal? TaxKernel.K.«massG».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
  if q < 0 then .unknown "massG is missing or invalid; explicit nonnegative net grams required" else
  match tobaccoMassRate26 (hsDigits c.hsRaw) with
  | none => .unknown "mass-class tobacco tariff code is not represented"
  | some rate =>
    if (q * rate) % 1000 != 0 then
      .unknown "assessment contains fractional BTN; monetary precision is not represented" else
    .due q ((q * rate) / 1000)
      ("Excise Tax Act 2025 ss.2,50,52,53(2),55-57, Schedule 1 " ++ hsDigits c.hsRaw ++
       s!"; Rules 2026 rr.103-104: Nu.{rate} per kg; base is net grams; ordinary home-consumption release, January-June 2026")

def tobaccoMassCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, _), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match tobaccoMassOutcome26 s x c j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified tobacco net weight" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def tobaccoMassNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, _), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match tobaccoMassOutcome26 s x c j with
    | .unknown why => some s!"5121 tobacco mass excise: line {i + 1}: {why}; not computed"
    | _ => none

/-- HS 8702 vehicles for ten or more persons including the driver, and HS 8704
vehicles for transport of goods, tractors, special-purpose vehicles, engine-fitted
chassis, works trucks and motorcycles. Schedule 1 percentages, read for 2026. Exact
classification and complete-line assessable values are inputs; fractional BTN
results remain uncomputed. Sources/conditions: owners/BT/TRANSPORT_EXCISE_2026.md and
owners/BT/REMAINING_VEHICLE_EXCISE_2026.md. -/
def transportRate26 (hs : String) : Option Int :=
  ([ ("87021000", 900),
     ("87022000", 500),
     ("87023000", 500),
     ("87024000", 0),
     ("87029000", 900),
     ("87041000", 900),
     ("87042100", 500),
     ("87042200", 900),
     ("87042300", 900),
     ("87043100", 500),
     ("87043200", 900),
     ("87044100", 500),
     ("87044200", 500),
     ("87044300", 500),
     ("87045100", 500),
     ("87045200", 500),
     ("87046000", 0),
     ("87049000", 900),
     ("87011000", 0),
     ("87012100", 0),
     ("87012200", 0),
     ("87012300", 0),
     ("87012400", 0),
     ("87012900", 0),
     ("87013000", 0),
     ("87019100", 0),
     ("87019200", 0),
     ("87019300", 0),
     ("87019400", 0),
     ("87019500", 0),
     ("87051000", 500),
     ("87052000", 500),
     ("87053000", 0),
     ("87054000", 500),
     ("87059000", 500),
     ("87060010", 500),
     ("87060020", 500),
     ("87060030", 1800),
     ("87060040", 900),
     ("87060050", 500),
     ("87091100", 0),
     ("87091900", 500),
     ("87111000", 900),
     ("87112000", 900),
     ("87113000", 2300),
     ("87114000", 2700),
     ("87115000", 4500),
     ("87116000", 0),
     ("87119020", 900),
     ("87119090", 4500)] : List (String × Int)).lookup hs

def transportOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  let hs := hsDigits c.hsRaw
  let numeric := String.ofList (c.hsRaw.toList.filter Char.isDigit)
  if !(["8701", "8702", "8704", "8705", "8706", "8709", "8711"].any (fun heading => numeric.startsWith heading)) then .none else
  if !hs.toList.all Char.isDigit then .unknown "transport vehicle HS has invalid characters" else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "transport vehicle HS contains invalid characters" else
  if s.good != .other then .unknown "transport vehicle HS conflicts with the supplied consumption category" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  match transportRate26 hs with
  | none => .unknown "transport vehicle tariff class is not represented; exact Schedule 1 code required"
  | some bp =>
    let law := "Excise Tax Act 2025 ss.2,50,53,58,60, Schedule 1 " ++ hs
    if bp == 0 then .due 0 0 (law ++ ": 0%; base not valued") else
    match readOrigin g j s with
    | .flag true =>
      let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
      if fob < 0 then .unknown "imported vehicle requires resolved whole-BTN btExciseFobValue under s.58(2)" else
      if (bp * fob) % BP != 0 then .unknown "assessment contains fractional BTN; monetary precision is not represented" else
      .due fob ((bp * fob) / BP)
        (law ++ "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
    | .flag false =>
      if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
      if (bp * v.exFactoryValue) % BP != 0 then .unknown "assessment contains fractional BTN; monetary precision is not represented" else
      .due v.exFactoryValue ((bp * v.exFactoryValue) / BP)
        (law ++ "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
    | _ => .unknown "vehicle origin is missing or invalid (imported or localGoods)"

def transportCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match transportOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified transport vehicles" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def transportNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match transportOutcome26 g s x c v j with
    | .unknown why => some s!"5121 transport vehicle: line {i + 1}: {why}; not computed"
    | _ => none

/-- Exact HS 85434000 electronic cigarettes and similar personal electric vaporising
devices: Schedule 1, 20% in 2026. Resolved complete-line valuation; no fractional
BTN rounding rule. Original quotes and conditions: owners/BT/DEVICE_EXCISE_2026.md. -/
def deviceOutcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX)
    (v : LineValueX) (j : Lean.Json) : CustomsOutcome :=
  let hs := hsDigits c.hsRaw
  let numeric := String.ofList (c.hsRaw.toList.filter Char.isDigit)
  if !numeric.startsWith "854340" then .none else
  if !hs.toList.all Char.isDigit then .unknown "vaporising device HS has invalid characters" else
  if !(c.hsRaw.toList.all (fun ch => ch.isDigit || ch == '.' || ch == ' ')) then
    .unknown "vaporising device HS contains invalid characters" else
  if s.good != .other then .unknown "vaporising device HS conflicts with the supplied consumption category" else
  if !fuelDate26 x.date then .unknown "date is invalid or outside the 2026 rule year" else
  let treatment := match j.getObjVal? TaxKernel.K.«btExciseTreatment».name with
    | .error _ => "ordinary"
    | .ok .null => "ordinary"
    | .ok (.str q) => q
    | _ => "unreadable"
  if treatment != "ordinary" then
    .unknown "special excise treatment is not computed; supply the applicable relief assessment separately" else
  if hs != "85434000" then
    .unknown "device tariff class is not represented; exact Schedule 1 code required" else
  let bp : Int := 2000
  let law := "Excise Tax Act 2025 ss.2,50,53,58,60, Schedule 1 " ++ hs
  match readOrigin g j s with
  | .flag true =>
    let fob := ((j.getObjVal? TaxKernel.K.«btExciseFobValue».name).toOption.bind fun value => value.getInt?.toOption).getD (-1)
    if fob < 0 then .unknown "imported device requires resolved whole-BTN btExciseFobValue under s.58(2)" else
    if (bp * fob) % BP != 0 then .unknown "assessment contains fractional BTN; monetary precision is not represented" else
    .due fob ((bp * fob) / BP)
      (law ++ "; Rules 2026 rr.106-107,115: supplied assessable FOB value in BTN; ordinary import release")
  | .flag false =>
    if v.exFactoryValue < 0 then .unknown "domestic exFactoryValue/manufacturerValue is missing or invalid" else
    if (bp * v.exFactoryValue) % BP != 0 then .unknown "assessment contains fractional BTN; monetary precision is not represented" else
    .due v.exFactoryValue ((bp * v.exFactoryValue) / BP)
      (law ++ "; Rules 2026 rr.112-114: domestic ex-factory value; ordinary release for consumption")
  | _ => .unknown "device origin is missing or invalid (imported or localGoods)"

def deviceCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match deviceOutcome26 g s x c v j with
    | .due value tax statute => some (flatCharge .excise "Excise tax on classified vaporising devices" tax
        (event := s!"line {i + 1} ({s.good.name})") (base := value) (bearer := .consumer) (statute := statute))
    | _ => none

def deviceNotes26 (g : CanonGlobal) : List String :=
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, v), i) =>
    let j := (TaxKernel.K.«consumption».arr g.raw)[i]?.getD Lean.Json.null
    match deviceOutcome26 g s x c v j with
    | .unknown why => some s!"5121 vaporising device: line {i + 1}: {why}; not computed"
    | _ => none

def exciseFamilies26 : List Family :=
  [{ exciseRuleFamily "Excise and green tax" exciseRules26 with run := fun _ g _ => specificCharges26 g ++ fuelCharges26 g ++ passengerCharges26 g ++ beverageCharges26 g ++ nicotineCharges26 g ++ tobaccoCountCharges26 g ++ tobaccoMassCharges26 g ++ transportCharges26 g ++ deviceCharges26 g }]

def exciseNotes26 (g : CanonGlobal) : List String :=
  (if (consumptionV g).any (fun (s, _, c, _) => s.good == .tobaccoOther &&
      !((String.ofList (c.hsRaw.toList.filter Char.isDigit)).startsWith "2404") &&
      !tobaccoCountClaim26 c.hsRaw && !tobaccoMassClaim26 c.hsRaw) then ["5121 Excise tax: cigars (Nu.40 per stick) and other tobacco (Nu.10,000/kg; chewing tobacco Nu.1,500/kg) not computed (grade C)"] else [])
  ++ fuelNotes26 g ++ specificNotes26 g ++ passengerNotes26 g ++ beverageNotes26 g ++ nicotineNotes26 g ++ tobaccoCountNotes26 g ++ tobaccoMassNotes26 g ++ transportNotes26 g ++ deviceNotes26 g

def dx26 (y : Nat) (s : Spend) (x : SpendX) : List Int :=
  if (specificDateNote26 s x).isSome then [] else
    (exciseRules26.filter (·.appliesTo y s x)).map (·.duty y s x)
-- every changed value: 10 l of 5 % beer = 0,5 l pure alcohol x 1200 = 600; 1 l of 40 % spirits = 480; 0,75 l of 12 % wine = 108
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx26 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2026-03-01" } == [600]
#guard dx26 2026 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := "2026-03-01" } == [480]
#guard dx26 2026 { good := .wine, amount := 0, quantity := 750, abvBp := 1200 } { date := "2026-03-01" } == [108]
-- 20 cigarettes: Nu.10 per stick = 200 in 2026; the 2025 rules give the 100 % sales tax on the price before it (100)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx26 2026 { good := .cigarettes, amount := 200, quantity := 20000 } { date := "2026-01-01" } == [200]
#guard BtGlobal.Consumption.dx 2025 { good := .cigarettes, amount := 200, quantity := 20000 } { date := "2025-12-31" } == [100]
-- year boundary: nothing on 31.12.2025 under the 2026 rules; beer not computed under the 2025 rules
#guard dx26 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2025-12-31" } == []
#guard BtGlobal.Consumption.dx 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2025-12-31" } == []

end BtGlobal.Y2026
