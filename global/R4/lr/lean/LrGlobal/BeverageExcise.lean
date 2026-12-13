import LrGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LrGlobal.BeverageExcise
open Lean TaxKernel TaxKernel.Global

inductive Kind where
  | juice | otherDrink

def Kind.heading : Kind → String
  | .juice => "2009"
  | .otherDrink => "2202"

def Kind.name : Kind → String
  | .juice => "Excise tax (juice)"
  | .otherDrink => "Excise tax (other non-alcoholic beverages)"

def Kind.cents (kind : Kind) (newRates imported : Bool) : Int :=
  if newRates then 45 else
  match kind with
  | .juice => if imported then 45 else 5
  | .otherDrink => if imported then 30 else 2

def kindFor (line : Json) : Except String (Option Kind) :=
  let category := TaxKernel.K.«good».str line
  let hs := ((CustomsX.ofJson line).hsRaw.code?).getD ""
  if hsCovers "2201" hs then .error "HS 2201: the scope in section 1106(a) and Schedule 1 differ"
  else
    let kind : Option Kind :=
      if hsCovers "2009" hs then some .juice else if hsCovers "2202" hs then some .otherDrink else none
    match kind with
    | some selected =>
      if (exciseUsdGoods.map Good.name).contains category || category == "cigarettes" ||
          TaxKernel.K.«exciseGood».str line == "cigarettes" then .error "HS heading and excise category conflict"
      else .ok (some selected)
    | none => if category == "nonAlcoholic" then .error "give the applicable HS 2009 or 2202 heading" else .ok none

def imported (facts : CanonGlobal) (line : Json) : Bool :=
  let origin := (CustomsX.ofJson line).origin
  let fromGoods := (strList facts.raw "importedGoods").contains (TaxKernel.K.«good».str line)
  let fromOrigin := if origin == TaxKernel.Global.OriginIn.domestic || origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.LR) then false
    -- L057 (reviewer D6 2026-12-12): any other origin given (a code, or text that is not one) makes the line imported
    else match origin with | .code _ | .bad _ => true | _ => fromGoods
  (SpendX.ofJson line "" fromOrigin).imported

structure RatedLine where
  kind : Kind
  spend : Spend
  cents : Int
  newRates : Bool

def assess (year : Nat) (facts : CanonGlobal) (line : Json) : Except String (Option RatedLine) := do
  if TaxKernel.K.«exciseExempt».bool line then return none
  let some kind ← kindFor line | return none
  if TaxKernel.K.«exciseTravellerPersonalUse».bool line then throw "traveller treatment requires a whole-import assessment"
  let quantity := TaxKernel.K.«quantity».int line (-1)
  if quantity < 0 then throw "beverage quantity missing or unreadable"
  if quantity == 0 then return none
  let supplied := TaxKernel.K.«date».str line
  let date := if supplied.isEmpty then eventDate facts else supplied
  let some (dateYear, day) := parseIsoDate date | throw "beverage event date is unreadable"
  if dateYear != year then throw s!"beverage event date is outside the {year} key"
  let newRates := year == 2026 && decide (startDay year "2026-04-01" ≤ day)
  let spend : Spend := { good := .nonAlcoholic, amount := TaxKernel.K.«amount».int line, quantity := quantity }
  return some { kind, spend, newRates, cents := kind.cents newRates (imported facts line) }

def assessment (year : Nat) (facts : CanonGlobal) : List (Except String (Option RatedLine)) :=
  (TaxKernel.K.«consumption».arr facts.raw).toList.map (assess year facts)

def RatedLine.charges (rated : RatedLine) (rate : FxRate) : List Charge :=
  let text := if rated.newRates then "Tax Amendment Act of December 2025, Schedule 1 and Part 3 (1 April 2026)"
    else "Liberia Revenue Code Schedule 1 (2020 consolidation; pre-April 2026 rates)"
  let excise : R4.Exc := {
    good := .nonAlcoholic
    name := rated.kind.name
    perUnitNum := rated.cents * rate.num
    perUnitDen := 100 * rate.den
    statute := s!"{text}, HS {rated.kind.heading}; ss. 1105, 1106(a), 1107, 1108(a), 1110(a); {rate.note}" }
  R4.exciseCharges [excise] [rated.spend]

def charges (year : Nat) (facts : CanonGlobal) : List Charge :=
  match fxFor facts TaxKernel.Global.Iso4217.USD none with
  | none => []
  | some rate => (assessment year facts).flatMap fun result => match result with
    | .ok (some rated) => rated.charges rate
    | _ => []

def notes (year : Nat) (facts : CanonGlobal) : List String :=
  let results := assessment year facts
  let rateMissing := (fxFor facts TaxKernel.Global.Iso4217.USD none).isNone && results.any fun result =>
    match result with | .ok (some _) => true | _ => false
  (if rateMissing then [fxUnknownLine "5121" "Beverage excise" "USD"] else []) ++
    results.filterMap fun result => match result with
      | .error reason => some ("5121 Beverage excise: not computed: " ++ reason)
      | .ok _ => none

def wrap (model : GlobalModel) : GlobalModel :=
  let year := (some model.year).getD 0
  if year != 2025 && year != 2026 then model else
  { model with
    families := model.families.map fun family =>
      if family.isFamily exciseUsd then
        { family with run := fun args facts prev => family.run args facts prev ++ charges year facts }
      else family
    unsupported := fun args facts => model.unsupported args facts ++ notes year facts }

def dated (model : DatedModel) : DatedModel :=
  { base := wrap model.base, years := model.years.map wrap }

-- provenance: statute (law/lr_tax_amendment_act_dec2025_s806_s1000_s1021_gl_20261212.md, Schedule 1 "Proposed" column,
-- in force 1 April 2026 (Part 3): HS 2009 juices "$0.45 / L")
-- 1 234.567 L at L$187.34: 1234567*45*18734/(100*100*1000) = 104077.70 -> 104077
#guard (({ kind := .juice, spend := { good := .nonAlcoholic, amount := 10000, quantity := 1234567 }, cents := 45, newRates := true } : RatedLine).charges LrGlobal.usdPinRate).map (·.due) == [104077]

end LrGlobal.BeverageExcise
