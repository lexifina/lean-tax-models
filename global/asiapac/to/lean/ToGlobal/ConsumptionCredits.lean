import ToGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ToGlobal.ConsumptionCredits
open TaxKernel TaxKernel.Global Lean

private inductive SupplyResult where
  | ordinary
  | priced (increase taxable output : Int)
  | unresolved (output : Option Int)

private def field (raw : Json) (key : String) : Json := (raw.getObjVal? key).toOption.getD .null

private structure BasketResult where
  spending : Int := 0
  taxableSpending : Int := 0
  due : Int := 0
  priced : Nat := 0
  missing : Nat := 0
  ordinary : Nat := 0

private def valued (entry : Json) : Bool :=
  let base := field entry TaxKernel.K.«consumptionTaxBase».name
  base != .null && base.getInt?.toOption != some 0

private def stated (entry : Json) : Bool :=
  let treatment := field entry TaxKernel.K.«consumptionTaxTreatment».name
  treatment != .null && treatment != .str ""

private def basket? (input : CanonGlobal) : Option BasketResult := Id.run do
  let entries := TaxKernel.K.«consumption».arr input.raw
  if input.entity != .household || !entries.any (fun entry => valued entry ||
    (stated entry && (field entry TaxKernel.K.«amount».name).getNum?.toOption.any (fun amount => amount.mantissa != 0))) then return none
  let mut result : BasketResult := {}
  for ((spend, extra), idx) in (consumptionX input).zipIdx do
    let entry := entries[idx]?.getD .null
    let treatment := TaxKernel.K.«consumptionTaxTreatment».str entry
    let base := (field entry TaxKernel.K.«consumptionTaxBase».name).getInt?.toOption
    let selected := stated entry || valued entry
    if !selected then
      if spend.amount != 0 then
        result := { result with
          spending := result.spending + spend.amount
          taxableSpending := result.taxableSpending + spend.amount
          due := result.due + Consumption.vat.embedded spend
          ordinary := result.ordinary + 1
          priced := result.priced + 1 }
      continue
    if (field entry TaxKernel.K.«amount».name).getInt?.toOption != some spend.amount || spend.amount < 0 ||
        (valued entry && !base.any (· > 0)) then
      result := { result with missing := result.missing + 1 }
      continue
    if spend.amount == 0 && !valued entry then continue
    let origin := (entry.getObjVal? TaxKernel.K.«imported».name).toOption
    let defaults := field input.raw TaxKernel.K.«importedGoods».name
    let originValid := origin.all (fun value => value == .null || value.getBool?.isOk) &&
      (origin.any (fun value => value.getBool?.isOk) || defaults == .null ||
        defaults.getArr?.toOption.any (fun values => values.all (fun value => value.getStr?.isOk)))
    let applicable := originValid && (treatment == "exempt" || treatment == "outside" || (!extra.imported && treatment == "zero"))
    let rate := Consumption.vat.standard
    let tax := if applicable then some 0 else if !originValid || treatment != "standard" then none
      else if extra.imported then base.bind fun value =>
        if value > 0 && value * rate % BP == 0 then some (divR .down (value * rate) BP) else none
      else if !valued entry then some (Consumption.vat.embedded spend) else none
    match tax with
    | none => result := { result with missing := result.missing + 1 }
    | some amount =>
      let taxable := if treatment == "standard" || treatment == "zero" then spend.amount else 0
      result := { result with
        spending := result.spending + spend.amount
        taxableSpending := result.taxableSpending + taxable
        due := result.due + amount
        priced := result.priced + 1 }
  return some result

private def householdCharges (input : CanonGlobal) (charges : List Charge) : List Charge :=
  match basket? input with
  | none => charges
  | some result => charges.filterMap fun item =>
    if item.oecd != .vat || item.event != "basket" then some item else if result.priced == 0 then none else
      some { item with
        base := result.spending
        relieved := result.taxableSpending
        gross := result.due
        due := result.due
        statute := "Consumption Tax Act ss 2, 5, 11(6), 13–14A: household incidence on represented purchases; stated treatment and statutory import value where applicable" }

private def householdNotes (input : CanonGlobal) (notes : List String) : List String :=
  match basket? input with
  | none => notes
  | some result => (notes.filter (fun note => !note.startsWith "Consumption Tax exempt and zero-rated supplies are set by Orders")) ++
      (if result.ordinary == 0 then [] else ["Consumption Tax Act s 5: unclassified basket purchases retain the ordinary standard-rate assumption"]) ++
      (if result.missing == 0 then [] else [s!"Consumption Tax Act ss 5, 11, 13–14A: {result.missing} household purchase(s) not priced; check treatment, amount, import status, statutory value and whole-unit precision. Basket incidence is incomplete."])

private def salesResult (input : CanonGlobal) : SupplyResult := Id.run do
  if input.entity != .company || input.company.sales.isEmpty then return .ordinary
  let company := field input.raw TaxKernel.K.«company».name
  let sales := TaxKernel.K.«sales».arr company
  let below := input.company.turnover ≤ Consumption.vat.threshold
  let registered := field company TaxKernel.K.«consumptionTaxRegistered».name == .bool true
  let relevant := fun sale => ((field sale TaxKernel.K.«net».name).getInt?.toOption != some 0 ||
    (field sale TaxKernel.K.«consumptionTaxBase».name != .null && (field sale TaxKernel.K.«consumptionTaxBase».name).getInt?.toOption != some 0))
  let tagged := sales.any fun sale => !(TaxKernel.K.«consumptionTaxTreatment».str sale).isEmpty && relevant sale
  let valued := sales.any fun sale => relevant sale && field sale TaxKernel.K.«consumptionTaxBase».name != .null &&
    (field sale TaxKernel.K.«consumptionTaxBase».name).getInt?.toOption != some 0 && field sale TaxKernel.K.«consumptionTaxBase».name != field sale TaxKernel.K.«net».name
  if (below && !registered) || (!below && !tagged && !valued) then return .ordinary
  if !(sales.any relevant) then return .ordinary
  if sales.size != input.company.sales.length then return .unresolved none
  let mut increase := 0
  let mut taxable := 0
  let mut output := 0
  for (sale, idx) in input.company.sales.zipIdx do
    let raw := sales[idx]?.getD .null
    let base := field raw TaxKernel.K.«consumptionTaxBase».name
    if (field raw TaxKernel.K.«net».name).getInt?.toOption != some sale.net || sale.net < 0 then return .unresolved none
    let some value := (if base == .null then some sale.net else base.getInt?.toOption) | return .unresolved none
    let treatment := TaxKernel.K.«consumptionTaxTreatment».str raw
    if value != sale.net then
      if sale.net == 0 || value < sale.net || !(treatment == "standard" || treatment == "zero") then return .unresolved none
      increase := increase + value - sale.net
    if sale.net != 0 then
      let exported := field raw TaxKernel.K.«export».name
      if exported != .null && !exported.getBool?.isOk then return .unresolved none
      match treatment with
      | "standard" =>
        if sale.exported || (Consumption.vat.standard * value) % BP != 0 then return .unresolved none
        taxable := taxable + value
        output := output + divR .down (Consumption.vat.standard * value) BP
      | "zero" => taxable := taxable + value
      | "exempt" | "outside" => pure ()
      | _ => return .unresolved none
  let purchases := field company TaxKernel.K.«inputs».name
  if (purchases != .null && !purchases.getArr?.isOk) ||
      !(TaxKernel.K.«inputs».arr company).all (fun entry => (field entry TaxKernel.K.«net».name).getInt?.toOption == some 0) then
    return .unresolved (some output)
  return .priced increase taxable output

private def supplies (item : Charge) := item.oecd == .vat && item.event == "supplies"

def ordinaryEntries (input : CanonGlobal) : Bool :=
  input.entity == .company && !input.company.inputs.isEmpty && !input.company.sales.isEmpty &&
    input.company.sales.all (fun sale => sale.net ≥ 0) && input.company.inputs.all (fun purchase => purchase.net ≥ 0)

def excess (item : Charge) : Bool := item.oecd == .vat && item.event == "supplies" && item.due < 0

def settle (input : CanonGlobal) (item : Charge) : Option Charge :=
  if !excess item then some item
  else if Consumption.vat.outputTax input.company.sales != 0 then none
  else some { item with
    gross := 0
    credit := 0
    due := 0
    statute := item.statute ++ "; Consumption Tax Act ss 16, 24: no modelled output tax; excess not booked as a refund" }

def withSettlement (model : GlobalModel) : GlobalModel :=
  let familyName := "5111 Consumption Tax"
  { model with
    families := model.families.map fun family => if family.name != familyName then family else
      { family with run := fun args input prior =>
          let charges := householdCharges input (family.run args input prior)
          match salesResult input with
          | .ordinary => if ordinaryEntries input then charges.filterMap (settle input) else charges
          | .unresolved _ => charges.filter fun item => !supplies item
          | .priced increase taxable output => charges.map fun item => if !supplies item then item else
              { item with
                base := item.base + increase
                relieved := taxable
                gross := output
                credit := 0
                due := output
                statute := if increase > 0 then "Consumption Tax Act ss 2–3, 5–8, 11(2), (4), 16: output on supplied statutory values and stated treatments; no input credit booked" else
                  "Consumption Tax Act ss 2, 5–8, 11, 16: output on represented supplies by effective registration and stated treatment; no input credit booked" } }
    unsupported := fun args input => householdNotes input (model.unsupported args input) ++ (match salesResult input with
      | .unresolved none => ["Consumption Tax Act ss 2, 5–8, 11: business supplies not priced; check treatment, statutory net value, effective registration and whole-unit precision"]
      | .unresolved (some output) => [s!"Consumption Tax Act ss 5, 16–17, 24: output on classified supplies {output} TOP; net tax not priced without eligible input credits and period allocation"]
      | .priced _ _ _ => []
      | .ordinary =>
        if ordinaryEntries input then
          (model.families.filter (fun family => family.name == familyName)).flatMap fun family =>
            ((family.run args input []).filter excess).map fun item =>
              s!"Consumption Tax Act ss 16–17, 24: modelled excess input tax {0 - item.due} TOP; monthly tax payable, use of eligible credits and any refund on written application are not computed from aggregate supplies and purchases."
        else []) }

def dated (model : DatedModel) : DatedModel :=
  { base := withSettlement model.base, years := model.years.map withSettlement }

end ToGlobal.ConsumptionCredits
