import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import RwGlobal.FamilyIds

namespace RwGlobal.Professional
open TaxKernel TaxKernel.Global Lean

private def title := "Personal income tax on business profit"
private def authority := "Law 027/2022 arts. 3(26), 11, 14 Table 2, 19 and 24–25 (Official Gazette 28/10/2022)"

private inductive Assessment where
  | outside
  | incomplete (reason : String)
  | assessed (line : Charge)

private def admissible (record : Json) (check : String → Json → Bool) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, value) => check key value
  | _ => false

private def personalVehicles (assets : Json) : Bool :=
  assets.getArr?.toOption.any fun rows => rows.all fun row =>
    TaxKernel.K.«kind».str row == "vehicle" && TaxKernel.K.«situs».str row == "RW" &&
    ["car", "motorcycle"].contains (TaxKernel.K.«vehicleKind».str row) && admissible row fun key value =>
      if key == "person" then value == toJson (0 : Nat)
      else if key == "heldTo" then value == Json.str ""
      else if key == "months" then value.getNat?.toOption.any (· ≤ 12)
      else ["kind", "situs", "vehicleKind", "value", "engineCcm", "engineCc", "engineKw", "fiscalHp", "co2GKm",
            "massKg", "fuel", "seats", "firstRegYear", "firstRegMonth", "firstRegDate", "registeredThisYear",
            "euroClass", "listPrice", "heldFrom", "km"].contains key

private def neutralForNet (key : String) (value : Json) : Bool :=
  if ["resident", "taxResident"].contains key then value == Json.bool true
  else if key == "yearsResident" then value.getNat?.toOption.any (· > 0)
  else if ["companyCarListPrice", "employerHousingValue", "qualifyingEquity"].contains key then false
  else value == toJson (0 : Nat) || value == Json.bool false || value == Json.arr #[]

private def goodsReturn (adult : Json) : Bool :=
  TaxKernel.K.«businessActivity».str adult == "goods" && (adult.getObjVal? TaxKernel.K.«simplifiedRegime».name).toOption == some (Json.bool true)

private def ordinaryFacts (g : CanonGlobal) (adult : Json) (reportedNet : Bool := false) (goods : Bool := false) (farm : Bool := false) : Bool :=
  let fits := fun (record : Json) (criterion : String → Json → Bool) => admissible record fun key value =>
    criterion key value || (reportedNet && neutralForNet key value)
  let household := g.household.raw
  let members := TaxKernel.K.«adults».arr household
  let separateAccounts := if farm then members.size == 1 else members.all fun person =>
    TaxKernel.K.«businessActivity».str person == "profession" || (goods && goodsReturn person) || fits person fun key value =>
      if key == "selfEmployment" && reportedNet then value.getInt?.isOk
      else if key == "age" || key == "wages" then value.getNat?.isOk
      else ["pension", "selfEmployment", "farmIncome"].contains key && value == toJson (0 : Nat)
  let personOK := fits adult fun key value =>
    ["age", "businessActivity", "businessRevenue", "businessCosts", "selfEmployment"].contains key ||
    (farm && ["farmIncome", "ownFarmSales", "rwRealRegimePitReturn"].contains key) ||
    (key == "simplifiedRegime" && value.getBool?.isOk) ||
    (["wages", "pension", "farmIncome"].contains key && value == toJson (0 : Int))
  let householdOK := fits household fun key value =>
    ["adults", "id", "year"].contains key || (key == "children" && value.getArr?.toOption.any fun children =>
      children.all fun child => admissible child fun field number => field == "age" && number.getNat?.isOk) ||
    (key == "married" && value.getBool?.isOk) ||
    (["w5Contrib", "rentalIncomeIsGrossRwandaImmovable"].contains key && value.getBool?.isOk) ||
    (["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"].contains key && value == toJson (0 : Int))
  let globalOK := fits g.raw fun key value =>
    ["id", "schema", "year", "date", "household", "entity", "consumption"].contains key ||
    (key == "rentalIncomeIsGrossRwandaImmovable" && value.getBool?.isOk) ||
    (key == "assets" && personalVehicles value) ||
    (["incomes", "disposals", "transfers", "purchases"].contains key && value == Json.arr #[])
  members.size == g.household.adults.length && separateAccounts && personOK && householdOK && globalOK

private def due (base : Nat) : Nat :=
  ((min base 1200000 - 720000) * 10 + (min base 2400000 - 1200000) * 20 + (base - 2400000) * 30) / 100

-- provenance: statute (expected values = numbers printed in the in-force text: Law n° 027/2022 art. 14 Table 2, law/rw_027-2022_art-014_gl_20261212.md)
/-- Law n° 027/2022 establishing taxes on income, art. 14 Table 2 (from the second year after commencement): annual taxable profit
0-720,000 0 %, 720,001-1,200,000 10 %, 1,200,001-2,400,000 20 %, 2,400,001 and more 30 %. Private definition: anchored here, not in
Anchors.lean. -/
theorem anchor_RwGlobal_Professional_due :
    due 500000 = 0 ∧ due 720000 = 0 ∧ due 1200000 = (1200000 - 720000) * 10 / 100 ∧
    due 2400000 = (1200000 - 720000) * 10 / 100 + (2400000 - 1200000) * 20 / 100 ∧
    due 3000000 = (1200000 - 720000) * 10 / 100 + (2400000 - 1200000) * 20 / 100 + (3000000 - 2400000) * 30 / 100 := by
  decide

-- provenance: statute (Law n° 027/2022 art. 14 Table 2; by hand: 480,000 x 10 % + 1,200,000 x 20 % + 1,056,000 x 30 % = 48,000 + 240,000 + 316,800 = 604,800)
#guard due 3456000 = 604800

private def annual (index reported profit : Nat) (basis : String := authority) : Assessment := Id.run do
  if profit % 1000 == 500 then
    let lower := profit / 1000 * 1000
    return .incomplete s!"equidistant taxable bases {lower} and {lower + 1000} RWF; annual tax {due lower} or {due (lower + 1000)} RWF"
  let rounded := (profit + 500) / 1000 * 1000
  return .assessed (charge .pit title reported (fun _ => (rounded : Int)) (fun _ => (due rounded : Int))
    (event := s!"adult {index + 1}") (statute := basis))

/-- Law n° 027/2022 art. 14 (micro-enterprise flat amounts; 3 % of turnover for annual turnover above FRW 12,000,000 up to
FRW 20,000,000): "From 2,000,000 to 4,000,000: 60,000; 4,000,001-7,000,000: 120,000; 7,000,001-10,000,000: 210,000;
10,000,001-12,000,000: 300,000" (law/rw_law027_2022.txt, English column near line 1350). Lifted from goodsAssessment, outputs unchanged. -/
def goodsTurnoverDue (sales : Nat) : Nat :=
  if sales ≤ 12000000 then
    if sales < 2000000 then 0 else if sales ≤ 4000000 then 60000 else if sales ≤ 7000000 then 120000
    else if sales ≤ 10000000 then 210000 else 300000
  else sales * 3 / 100

-- provenance: statute (Law n° 027/2022 art. 14 micro-enterprise table and 3 % rate; band edges and 3 % of 17,654,300 = 529,629 by hand)
theorem anchor_RwGlobal_Professional_goodsTurnoverDue :
    goodsTurnoverDue 1999999 = 0 ∧ goodsTurnoverDue 2000000 = 60000 ∧ goodsTurnoverDue 4000000 = 60000 ∧
    goodsTurnoverDue 4000001 = 120000 ∧ goodsTurnoverDue 7000000 = 120000 ∧ goodsTurnoverDue 7000001 = 210000 ∧
    goodsTurnoverDue 10000000 = 210000 ∧ goodsTurnoverDue 10000001 = 300000 ∧ goodsTurnoverDue 12000000 = 300000 ∧
    goodsTurnoverDue 12000100 = 360003 ∧ goodsTurnoverDue 17654300 = 529629 := by decide

private def goodsTitle := "Personal income tax on ordinary goods turnover"

private def goodsAssessment (g : CanonGlobal) (adult : Json) (index : Nat) : Assessment := Id.run do
  let field := fun key => (adult.getObjVal? key).toOption
  if !ordinaryFacts g adult true true then return .incomplete "other sources, farm or carriage activity, residence, return or period facts require separate assessment"
  let some sales := (field "businessRevenue").bind (fun value => value.getNat?.toOption)
    | return .incomplete "annual ordinary gross sales are missing or invalid"
  let costs := (field "businessCosts").bind (fun value => value.getNat?.toOption)
  let net := (field "selfEmployment").bind (fun value => value.getInt?.toOption)
  if ((field "businessCosts").isSome && costs.isNone) || ((field "selfEmployment").isSome && net.isNone) then
    return .incomplete "invalid annual deductible costs or reported net profit"
  if let some expenses := costs then
    if !net.all (· == (sales : Int) - expenses) then return .incomplete "reported net profit does not reconcile to annual sales less deductible costs"
  if sales > 20000000 then
    let some profit := (costs.map (fun expenses => sales - expenses)).orElse (fun _ => net.map Int.toNat)
      | return .incomplete "annual sales exceed the turnover regime; net profit or deductible expenses are required for the ordinary actual-profit assessment"
    return annual index sales profit "Law 027/2022 arts. 3(5), 14 Table 2, 19 and 24–25 (Official Gazette 28/10/2022): ordinary annual sales above the turnover range, actual-profit assessment"
  let amount := goodsTurnoverDue sales
  if sales > 12000000 && sales * 3 % 100 != 0 then
    return .incomplete s!"3% of annual turnover is exactly {sales * 3}/100 RWF; whole-franc settlement not established"
  return .assessed (charge .pit goodsTitle sales id (fun _ => (amount : Int)) (event := s!"adult {index + 1}")
    (statute := "Law 027/2022 arts. 3(5–6) and 14 (Official Gazette 28/10/2022): annual ordinary goods receipts on turnover basis; own farm output, paid carriage and actual-profit filing are separate"))

private def farmInput (adult : Json) : Bool :=
  ["ownFarmSales", "farmIncome"].any fun key => (adult.getObjVal? key).toOption.any fun value =>
    value != toJson (0 : Nat) && value != Json.null

private def farmScope (g : CanonGlobal) (adult : Json) : Bool :=
  ordinaryFacts g adult true false true &&
    (adult.getObjVal? TaxKernel.K.«businessActivity».name).toOption.all (· == Json.str "goods")

private def farmProfit (adult : Json) : Option Int := do
  let field := fun key => (adult.getObjVal? key).toOption
  let sales := (field "ownFarmSales").bind (fun value => value.getNat?.toOption)
  guard ((field "businessRevenue").all (fun value => sales.isSome && value.getNat?.toOption == sales))
  let costs := (field "businessCosts").bind (fun value => value.getNat?.toOption)
  guard ((field "businessCosts").isNone || costs.isSome)
  let fromBooks := sales.bind fun receipts => costs.map fun expenses => (receipts : Int) - expenses
  let reported := (field "farmIncome").bind (fun value => value.getInt?.toOption)
  guard ((field "farmIncome").isNone || reported.isSome)
  guard (reported.isSome || (field "businessRevenue").isSome)
  let profit ← reported.orElse fun _ => fromBooks
  guard (fromBooks.all (· == profit) && sales.all (fun receipts => profit ≤ (receipts : Int)))
  guard ((field "selfEmployment").all (fun value => value == toJson (0 : Nat) || value.getInt?.toOption == some profit))
  return profit

private def farmFiling (year : String) (record : Json) : Except String Unit := do
  unless admissible record (fun key _ => ["periodStart", "periodEnd", "notifiedOn", "submittedOn"].contains key) do
    throw "expected the dates of the actual-profit return and its notification, without additional status or amendment facts"
  let start := TaxKernel.K.«periodStart».str record
  let finish := TaxKernel.K.«periodEnd».str record
  if start != year ++ "-01-01" || finish != year ++ "-12-31" then
    throw "the actual-profit return does not cover this entire calendar tax year"
  let notified := TaxKernel.K.«notifiedOn».str record
  if !validDate notified || notified < "2022-10-28" || notified > start then
    throw "a notification under the current Act effective for the full period has not been established"
  let submitted := TaxKernel.K.«submittedOn».str record
  if !validDate submitted || submitted ≤ finish then
    throw "submission of the annual actual-profit return after period close has not been established"

private def exemptFarmTitle := "Personal income tax on exempt own agricultural or livestock sales"

private def farmAssessment (year : String) (g : CanonGlobal) (adult : Json) (index : Nat) : Assessment := Id.run do
  if !farmScope g adult then return .incomplete "separate sources, taxpayers or residence require separate assessment"
  let some sales := (adult.getObjVal? TaxKernel.K.«ownFarmSales».name).toOption.bind (fun value => value.getNat?.toOption)
    | return .incomplete "annual sales from the adult's own agricultural or livestock production are missing or invalid"
  let some profit := farmProfit adult | do
    let field := fun key => (adult.getObjVal? key).toOption
    if sales > 0 && sales ≤ 12000000 && (field "businessRevenue").all (· == toJson sales) &&
        (field "farmIncome").isNone && (field "businessCosts").isNone && (field "selfEmployment").all (· == toJson (0 : Nat)) then
      return .assessed (charge .pit exemptFarmTitle sales (fun _ => 0) (fun _ => 0) (event := s!"adult {index + 1}")
        (statute := "Law 027/2022 art. 21: annual sales from the person's own agricultural or livestock activity do not exceed RWF 12,000,000; sales establish exemption, not net profit"))
    return .incomplete "farm net, sales and costs are missing, inconsistent or include other trading"
  if sales > 12000000 && (adult.getObjVal? TaxKernel.K.«simplifiedRegime».name).toOption == some (Json.bool true) then
    return .incomplete "allocation under a small-business return or a conflicting turnover method is not established"
  if sales > 12000000 && sales ≤ 20000000 then
    let defaultReason := "allocation under a small-business return or a conflicting turnover method is not established"
    let some record := (adult.getObjVal? TaxKernel.K.«rwRealRegimePitReturn».name).toOption | return .incomplete defaultReason
    if record == Json.null || record == toJson (0 : Nat) || record == Json.bool false || record == Json.mkObj [] then return .incomplete defaultReason
    if let .error reason := farmFiling year record then return .incomplete reason
    return annual index profit.toNat (profit.toNat - 12000000) "Law 027/2022 arts. 14 and 21; Law 020/2023 art. 16: notified actual-profit method, full-year PIT return, RWF 12,000,000 excluded from own agricultural or livestock income"
  let taxable := if sales ≤ 12000000 then 0 else profit.toNat - 12000000
  return annual index profit.toNat taxable "Law 027/2022 arts. 11, 14 Table 2, 19 and 21: own agricultural or livestock sales up to RWF 12,000,000 exempt; otherwise RWF 12,000,000 excluded from taxable income on the actual-profit basis"

private def assess (year : String) (g : CanonGlobal) (index : Nat) : Assessment := Id.run do
  let adult := adultJson g index
  let field := fun key => (adult.getObjVal? key).toOption
  if g.entity != .household then return .outside
  if farmInput adult then return farmAssessment year g adult index
  if goodsReturn adult then return goodsAssessment g adult index
  if (field "businessActivity").isNone then
    if !(field "businessRevenue").all (· == toJson (0 : Nat)) || !(field "businessCosts").all (· == toJson (0 : Nat)) ||
        !(field "simplifiedRegime").all (· == Json.bool false) || !ordinaryFacts g adult true then return .outside
    let some net := (field "selfEmployment").bind (fun value => value.getInt?.toOption) | return .outside
    if net ≤ 0 then return .outside
    return annual index net.toNat net.toNat "Law 027/2022 arts. 11, 14 Table 2 and 19 (Official Gazette 28/10/2022): reported net business profit on the ordinary actual-profit basis; net alone does not determine a turnover or special regime"
  if TaxKernel.K.«businessActivity».str adult != "profession" then return .outside
  if (field "businessRevenue").isNone && (field "businessCosts").isNone then
    let some net := field "selfEmployment" | return .outside
    if !ordinaryFacts g adult then return .outside
    let .ok profit := net.getInt? | return .incomplete "reported annual net profit is not a whole amount"
    return annual index profit.toNat profit.toNat
  if !ordinaryFacts g adult then return .incomplete "other income, household members or additional facts require separate assessment"
  let some revenue := (field "businessRevenue").bind (fun value => value.getNat?.toOption)
    | return .incomplete "annual gross receipts missing or not a nonnegative whole amount"
  let some costs := (field "businessCosts").bind (fun value => value.getNat?.toOption)
    | return .incomplete "actual deductible costs missing or not a nonnegative whole amount"
  if let some net := field "selfEmployment" then
    if net.getInt?.toOption != some ((revenue : Int) - costs) then
      return .incomplete "reported net profit does not reconcile to receipts less costs"
  return annual index revenue (revenue - costs)

private def results (year : String) (g : CanonGlobal) := g.household.adults.zipIdx.map fun (_, index) => (s!"adult {index + 1}", assess year g index)

private def route (year : String) (family : Family) : Family :=
  if family.id != some RwGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads then family else
  { family with run := fun args g prior =>
      let outcomes := results year g
      let keep := fun (line : Charge) => !(line.oecd == .pit && line.tax == title && outcomes.any fun (event, outcome) =>
        event == line.event && (match outcome with | .outside => false | _ => true))
      (family.run args g prior).filter keep ++ outcomes.filterMap fun (_, outcome) =>
        match outcome with | .assessed line => some line | _ => none }

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map (route (toString model.year))
    pit := fun args household =>
      let output := model.pit args household
      let notes := TaxKernel.K.«unsupported».arr output
      -- Match the legacy scope notice's Law 027/2022 art. 14 citation.
      let clarified := notes.map fun item => if item == Json.str "business profits (Law 027/2022 art. 14 annual tables) not modelled" then
        Json.str "Business profit is outside this payroll subtotal; see the separate annual business income tax assessment and qualifications in the global journal." else item
      if clarified == notes then output else output.setObjVal! TaxKernel.K.«unsupported».name (Json.arr clarified)
    unsupported := fun args g => model.unsupported args g ++ (results (toString model.year) g).zipIdx.filterMap fun ((event, outcome), index) => match outcome with
        | .incomplete reason => if farmInput (adultJson g index) then
            some s!"Own agricultural or livestock income tax ({event}): {reason}; annual assessment not computed. Resource totals may be partial if the net is not separately established."
          else if TaxKernel.K.«businessActivity».str (adultJson g index) == "profession" then
            some s!"Professional income tax ({event}): {reason}; annual professional assessment not computed."
          else if goodsReturn (adultJson g index) then some s!"Goods business income tax ({event}): {reason}; annual assessment not computed."
          else some s!"Business income tax ({event}): {reason}; annual actual-profit assessment not computed."
        | .assessed line => if line.tax == exemptFarmTitle then
            some s!"Own agricultural or livestock income ({event}): tax on own sales is exempt; net resources are unknown without separately established profit or accounts. Gross and net household totals are partial."
          else if line.tax == goodsTitle && ((adultJson g index).getObjVal? TaxKernel.K.«selfEmployment».name).toOption.isNone &&
            ((adultJson g index).getObjVal? TaxKernel.K.«businessCosts».name).toOption.isNone then
            some s!"Goods business income ({event}): turnover tax is computed, but net resources are unknown without annual net profit or deductible costs." else none
        | _ => none }

def dated (model : DatedModel) : DatedModel := { model with base := wrap model.base, years := model.years.map wrap }

private def withNet (entity : CanonGlobal) (adult : Json) : Json := Id.run do
  if farmInput adult then
    if !farmScope entity adult then return adult
    let some profit := farmProfit adult | return adult
    return adult.setObjVal! TaxKernel.K.«selfEmployment».name (toJson profit)
  let goods := goodsReturn adult
  if (!goods && TaxKernel.K.«businessActivity».str adult != "profession") || (adult.getObjVal? TaxKernel.K.«selfEmployment».name).isOk ||
      !ordinaryFacts entity adult goods goods then return adult
  let .ok revenue := (adult.getObjVal? TaxKernel.K.«businessRevenue».name).bind Json.getNat? | return adult
  let .ok costs := (adult.getObjVal? TaxKernel.K.«businessCosts».name).bind Json.getNat? | return adult
  return adult.setObjVal! TaxKernel.K.«selfEmployment».name (toJson ((revenue : Int) - costs))

private def resourceLine (lawDate : Option String) (line : String) : String := Id.run do
  if !line.contains "businessActivity" && !line.contains "ownFarmSales" && !line.contains "farmIncome" && !line.contains "\\" then return line
  let .ok raw := Json.parse line | return line
  let .ok checked := jsonGuard lawDate raw | return line
  let .ok entity := parseGlobal (checked.getD raw) | return line
  if ![2025, 2026].contains (lineWhen lawDate entity).year || entity.entity != .household then return line
  let .ok household := raw.getObjVal? TaxKernel.K.«household».name | return line
  let adults := TaxKernel.K.«adults».arr household
  let updated := adults.map (withNet entity)
  if updated == adults then return line
  return (raw.setObjVal! TaxKernel.K.«household».name (household.setObjVal! TaxKernel.K.«adults».name (Json.arr updated))).compress ++ "\n"

def mainWithResources (legacy : List String → IO UInt32) (model : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return ← legacy args
  let input ← IO.getStdin
  let date := (dateArg (args.filter (· != "--global"))).1
  IO.withStdin { input with getLine := do return resourceLine date (← input.getLine) } (datedMain legacy model args)


/-! O5D pins (13 Dec 2026) for probe survivors. Expected values worked out by hand from Law n° 027/2022 art. 14 Table 2
(law/rw_027-2022_art-014_gl_20261212.md: "Taxable income is rounded to the nearest thousand Rwandan francs (FRW 1,000)"),
art. 3(5°)/(6°) (turnover ranges, law/rw_law027_2022.txt) and art. 21 (own agricultural or livestock sales: "exempt if the
turnover ... do not exceed twelve million Rwanda francs (FRW 12,000,000)"; above it "the latter amount is excluded from the
taxable income"). -/
private def o5dGoods (rev costs : Nat) : CanonGlobal :=
  (parseGlobal (Json.mkObj [("id", Json.str "p"), ("year", toJson (2026 : Nat)), ("household", Json.mkObj [("id", Json.str "p"),
    ("year", toJson (2026 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", toJson (40 : Nat)), ("businessActivity", Json.str "goods"),
    ("simplifiedRegime", Json.bool true), ("businessRevenue", toJson rev), ("businessCosts", toJson costs)]])])])).toOption.get!
private def o5dFarm (fields : List (String × Json)) : CanonGlobal :=
  (parseGlobal (Json.mkObj [("id", Json.str "p"), ("year", toJson (2026 : Nat)), ("household", Json.mkObj [("id", Json.str "p"),
    ("year", toJson (2026 : Nat)), ("adults", Json.arr #[Json.mkObj ([("age", toJson (40 : Nat)),
    ("businessActivity", Json.str "goods")] ++ fields)])])])).toOption.get!
private def o5dDue (a : Assessment) : Option (Int × Int) :=
  match a with
  | .assessed c => some (c.relieved, c.due)
  | _ => none
private def o5dIncomplete (a : Assessment) : Bool :=
  match a with
  | .incomplete _ => true
  | _ => false

-- provenance: statute (art. 14 rounding to the nearest FRW 1,000: 3,456,700 -> 3,457,000; tax 480,000 x 10 % + 1,200,000 x 20 % + 1,057,000 x 30 % = 48,000 + 240,000 + 317,100 = 605,100)
#guard o5dDue (annual 0 0 3456700) == some (3457000, 605100)
-- provenance: statute (art. 14 rounding: 3,456,400 -> 3,456,000; 48,000 + 240,000 + 1,056,000 x 30 % = 604,800)
#guard o5dDue (annual 0 0 3456400) == some (3456000, 604800)
-- provenance: statute (art. 14: 3,456,500 is equidistant from two thousands; the text gives no tie rule, so the model leaves it open)
#guard o5dIncomplete (annual 0 0 3456500)
-- provenance: statute (art. 3(5°): sales 23,456,700 > FRW 20,000,000 -> actual profit 3,456,700 -> 3,457,000 -> 605,100)
#guard o5dDue (assess "2026" (o5dGoods 23456700 20000000) 0) == some (3457000, 605100)
-- provenance: statute (art. 3(6°)/14: sales 20,000,000 stays in the 3 % range: 20,000,000 x 3 % = 600,000)
#guard o5dDue (assess "2026" (o5dGoods 20000000 1000) 0) == some (20000000, 600000)
-- provenance: statute (art. 14: sales 17,654,300 x 3 % = 529,629)
#guard o5dDue (assess "2026" (o5dGoods 17654300 1000) 0) == some (17654300, 529629)
-- provenance: statute (art. 14 micro-enterprise table: 10,000,001-12,000,000 -> 300,000; 12,000,000 is still in the flat table)
#guard o5dDue (assess "2026" (o5dGoods 12000000 1000) 0) == some (12000000, 300000)
-- provenance: statute (art. 21: own farm sales 12,000,000 do not exceed FRW 12,000,000 -> exempt, tax 0)
#guard o5dDue (assess "2026" (o5dFarm [("ownFarmSales", toJson (12000000 : Nat)), ("businessRevenue", toJson (12000000 : Nat))]) 0) == some (0, 0)
-- provenance: statute (art. 21: farm sales 12,000,001 exceed the exemption; with no profit facts the model leaves it open)
#guard o5dIncomplete (assess "2026" (o5dFarm [("ownFarmSales", toJson (12000001 : Nat)), ("businessRevenue", toJson (12000001 : Nat))]) 0)
-- provenance: statute (art. 21: farm sales 23,456,789 > 20,000,000, profit 15,456,700 less FRW 12,000,000 = 3,456,700 -> 3,457,000 -> 605,100)
#guard o5dDue (assess "2026" (o5dFarm [("ownFarmSales", toJson (23456789 : Nat)), ("farmIncome", toJson (15456700 : Nat))]) 0) == some (3457000, 605100)
-- provenance: statute (art. 21 with art. 3(6°): farm sales 20,000,000, in the 12M-20M range, need a notified actual-profit return; none given -> open)
#guard o5dIncomplete (assess "2026" (o5dFarm [("ownFarmSales", toJson (20000000 : Nat)), ("farmIncome", toJson (15456700 : Nat))]) 0)
-- provenance: statute (art. 21: farm sales 20,000,001 > 20,000,000 -> actual profit 15,456,700 - 12,000,000 = 3,456,700 -> 605,100)
#guard o5dDue (assess "2026" (o5dFarm [("ownFarmSales", toJson (20000001 : Nat)), ("farmIncome", toJson (15456700 : Nat))]) 0) == some (3457000, 605100)
-- provenance: statute (art. 21: farm sales 12,000,000 with stated profit 11,456,700 -> exempt, tax 0)
#guard o5dDue (assess "2026" (o5dFarm [("ownFarmSales", toJson (12000000 : Nat)), ("farmIncome", toJson (11456700 : Nat))]) 0) == some (0, 0)
-- provenance: statute (art. 21: farm sales 12,000,001 under the stated simplified regime -> allocation not established, open)
#guard o5dIncomplete (assess "2026" (o5dFarm [("ownFarmSales", toJson (12000001 : Nat)), ("farmIncome", toJson (11456700 : Nat)), ("simplifiedRegime", Json.bool true)]) 0)
-- provenance: statute (art. 21: farm sales 12,000,000 under the stated simplified regime are within the exemption, tax 0)
#guard o5dDue (assess "2026" (o5dFarm [("ownFarmSales", toJson (12000000 : Nat)), ("farmIncome", toJson (11456700 : Nat)), ("simplifiedRegime", Json.bool true)]) 0) == some (0, 0)

end RwGlobal.Professional
