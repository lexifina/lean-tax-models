import TaxKernel.Global2
import RwGlobal.RoadCarrier
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RwGlobal.Turnover
open TaxKernel TaxKernel.Global Lean

private inductive Assessment where
  | unchanged
  | unresolved (reason : String)
  | turnover (sales amount : Nat)
  | carrier (vehicles amount : Nat)
  | listed (percent : Nat)

private def title := "Corporate income tax"
private def authority := "Law 027/2022 arts. 3(5-6) and 49, including the annual turnover table in art. 14 (Official Gazette 28/10/2022)"

private def ordinary (record : Json) : Bool :=
  ["manufacturing", "commercialTrading"].contains (TaxKernel.K.«sector».str record)

private def quiet (value : Json) : Bool :=
  value == toJson (0 : Nat) || value == Json.bool false || value == Json.arr #[] || value == Json.str ""

private def vehicleHoldings (value : Json) (assets : Bool) : Bool :=
  value.getArr?.toOption.any fun rows => rows.all fun row => match row with
    | .obj fields => (!assets || TaxKernel.K.«kind».str row == "vehicle") && fields.toList.all fun (key, item) =>
        if key == "situs" then item == Json.str "RW" || item == Json.str "" else
        ["kind", "vehicleKind", "value", "engineCcm", "engineCc", "engineKw", "fiscalHp", "co2GKm", "massKg",
         "fuel", "seats", "firstRegYear", "firstRegMonth", "firstRegDate", "months", "registeredThisYear",
         "euroClass", "listPrice", "heldFrom", "heldTo", "km"].contains key || quiet item
    | _ => false

private def incomingEntries (value : Json) : Bool :=
  value.getArr?.toOption.any fun rows => rows.all fun row => match row with
    | .obj _ => (row.getObjVal? TaxKernel.K.«procedure».name).toOption.all (fun procedure => procedure == Json.str "homeConsumption") &&
        ((row.getObjVal? TaxKernel.K.«items».name).toOption.any fun items => items.getArr?.toOption.any fun products => products.all fun product => product.getObj?.isOk)
    | _ => false

private def scope (year : String) (entity : CanonGlobal) (record : Json) : Bool :=
  let companyOK := match record with
    | .obj fields => fields.toList.all fun (key, value) =>
      if ["resident", "taxResident"].contains key then value == Json.bool true
      else if key == "vehicles" then vehicleHoldings value false
      else if key == "accountingPeriodMonths" then value == toJson (12 : Nat) || value == toJson (0 : Nat)
      else if key == "businessYearStart" then value == Json.str "" || value == Json.str (year ++ "-01-01")
      else ["sector", "turnover", "profit", "lossesForward", "payroll", "employees", "paymentsAbroad", "inputs",
            "vatRegistered", "turnoverRegime", "rwRealRegimeCitReturnYear", "initialListing"].contains key || quiet value
    | _ => false
  let outerOK := match entity.raw with
    | .obj fields => fields.toList.all fun (key, value) =>
      if key == "customsEntries" then incomingEntries value
      else if key == "assets" then vehicleHoldings value true
      else ["id", "entity", "schema", "year", "date", "company", "consumption"].contains key || quiet value
    | _ => false
  ordinary record && companyOK && outerOK

private def listing (year : String) (entity : CanonGlobal) (record : Json) : Option Assessment := Id.run do
  let field := fun key => (record.getObjVal? key).toOption
  let some entry := field "initialListing" | return none
  if quiet entry || entry == Json.null || entry == Json.mkObj [] then return none
  let incomplete := fun (why : String) => some (Assessment.unresolved ("first listing: " ++ why))
  let .obj fields := entry | return incomplete "expected the issuer's admission and completed sale record"
  if !fields.toList.all (fun (key, _) => ["marketCountry", "date", "issuedShares", "sharesSoldToPublic"].contains key) then
    return incomplete "additional sale, class or admission facts require separate assessment"
  let market := TaxKernel.K.«marketCountry».str entry
  if market.length != 2 || !market.toList.all Char.isUpper then return incomplete "market country is missing or invalid"
  if market != "RW" then return none
  if !scope year entity record then return incomplete "not an ordinary domestic calendar-year company or a separate status or income is present"
  let admission := TaxKernel.K.«date».str entry
  if !validDate admission then return incomplete "invalid first admission date"
  let some listedYear := dateYear? admission | return incomplete "invalid admission year"
  let some taxYear := year.toNat? | return incomplete "invalid tax year"
  let january := admission == toString listedYear ++ "-01-01"
  if listedYear > taxYear || listedYear + 5 < taxYear || (listedYear + 5 == taxYear && january) then return none
  let count := fun key => (entry.getObjVal? key).toOption.bind fun number => number.getNat?.toOption
  let some issued := count "issuedShares" | return incomplete "total issued shares at admission are missing or invalid"
  let some sold := count "sharesSoldToPublic" | return incomplete "completed public sales by the issuer are missing or invalid"
  if issued == 0 || sold > issued then return incomplete "inconsistent issued or sold share counts"
  if sold * 100 < issued * 30 then return none
  if (listedYear == taxYear && !january) || listedYear + 5 == taxYear then
    return incomplete "the tax period crosses admission or the fifth anniversary; split-period profit has not been established"
  let turnover := (field "turnover").bind fun value => value.getNat?.toOption
  let filed := field "rwRealRegimeCitReturnYear"
  let actual := filed == some (toJson taxYear)
  if ((field "turnover").isSome && turnover.isNone) || (filed.isSome && filed != some (toJson (0 : Nat)) && !actual) ||
      !(field "turnoverRegime").all (· == Json.bool false) || (!actual && !turnover.any (· > 20000000)) then
    return incomplete "ordinary actual-profit assessment is not established for the year"
  if !(field "profit").any (fun value => value.getInt?.isOk) || !(field "lossesForward").all (fun value => value.getNat?.isOk) then
    return incomplete "annual profit, loss or eligible loss balance is missing or invalid"
  return some (.listed (if sold * 100 ≥ issued * 40 then 20 else 25))

private def flat (sales : Nat) : Nat :=
  if sales < 2000000 then 0 else if sales ≤ 4000000 then 60000 else if sales ≤ 7000000 then 120000
  else if sales ≤ 10000000 then 210000 else 300000

private def assess (year : String) (entity : CanonGlobal) : Assessment := Id.run do
  if entity.entity != .company then return .unchanged
  let record := companyJson entity
  if let some result := listing year entity record then return result
  match RoadCarrier.assess year entity record with
  | .outside => pure ()
  | .incomplete reason => return .unresolved ("road transport: " ++ reason)
  | .actual => return .unchanged
  | .flat vehicles amount => return .carrier vehicles amount
  let field := fun key => (record.getObjVal? key).toOption
  let selected := field "turnoverRegime"
  let reported := field "rwRealRegimeCitReturnYear"
  let real := reported.isSome && reported != some (toJson (0 : Nat))
  let selectedTurnover := selected == some (Json.bool true)
  if !ordinary record && !selectedTurnover && !real then return .unchanged
  let amount := (field "turnover").bind (fun number => number.getNat?.toOption)
  if amount.any (· > 20000000) then return .unchanged
  if !real && !selectedTurnover && ((field "turnover").isNone || amount == some 0) then return .unchanged
  if !scope year entity record then return .unresolved "activity, residence, special status, other income or accounting period is outside the ordinary domestic annual calculation"
  if selected.isSome && !(selected.any fun value => value.getBool?.isOk) then return .unresolved "turnover method is not a Boolean"
  if real then
    if (reported.bind fun value => value.getNat?.toOption) != year.toNat? || selectedTurnover then
      return .unresolved "annual real-regime return year is invalid, different or conflicts with the stated turnover method"
    if !((field "profit").any fun value => value.getInt?.isOk) then return .unresolved "the stated real-regime return lacks its annual profit or loss"
    if (field "turnover").isSome && amount.isNone then return .unresolved "reported annual turnover is invalid"
    return .unchanged
  let some sales := amount | return .unresolved "annual turnover is absent or invalid"
  if sales ≤ 12000000 then return .turnover sales (flat sales)
  if sales * 3 % 100 != 0 then return .unresolved s!"3% of annual turnover is {sales * 3}/100 RWF; whole-franc settlement has not been established"
  return .turnover sales (sales * 3 / 100)

private def route (year : String) (family : Family) : Family :=
  if family.name != "1200 Corporate income tax" then family else
  { family with run := fun args entity prior =>
      let lines := family.run args entity prior
      match assess year entity with
      | .unchanged => lines
      | outcome => lines.filterMap fun line =>
        if line.oecd != .cit || line.tax != title || line.event != "year" then some line else
        match outcome with
        | .listed percent => some (charge .cit title line.base (fun _ => line.relieved) (fun base => base * (percent : Int) / 100)
            (credit := line.credit) (statute := s!"Law 027/2022 art. 48(1)-(2) as replaced by Law 051/2023 art. 2: {percent}% on taxable company profit following first Rwanda listing and completed public sale"))
        | .carrier vehicles amount => some (charge .cit title vehicles id (fun _ => (amount : Int))
            (statute := "Law 027/2022 art. 49(3) and annex: annual flat income tax per operating vehicle; base counts vehicles, not sales or value"))
        | .turnover sales amount => some (charge .cit title sales id (fun _ => (amount : Int)) (statute := authority))
        | _ => none }

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families.map (route model.year), unsupported := fun args entity =>
      let notes := model.unsupported args entity
      match assess model.year entity with
      | .listed _ => (notes.filter (· != "Law 027/2022 art. 48: reduced rates for newly listed companies and incentive regimes not applied")) ++
          ["Other corporate investment incentives are not assessed."]
      | outcome => notes ++ (match outcome with
      | .unresolved reason => ["Corporate income tax: " ++ reason ++ "; no annual CIT amount assessed."]
      | .carrier .. => if ((companyJson entity).getObjVal? TaxKernel.K.«profit».name).isOk then [] else
          ["Annual corporate tax is calculated on operating vehicles. Without operating profit, the reported net is not business proceeds."]
      | .turnover .. => if ((companyJson entity).getObjVal? TaxKernel.K.«profit».name).isOk then [] else
          ["Annual corporate tax is calculated on turnover. Without operating profit, the reported net is not business proceeds."]
      | _ => []) }

def dated (model : DatedModel) : DatedModel := { model with base := wrap model.base, years := model.years.map wrap }

end RwGlobal.Turnover
