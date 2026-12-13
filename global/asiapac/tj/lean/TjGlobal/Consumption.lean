import TjGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Tajikistan 2025: VAT (5111); excises (5121) not modelled (rates set by the Government)

Source: Tax Code of the Republic of Tajikistan (2021) as amended to 14.05.2025, official English and Tajik texts on
the build server (`world/B05-former-ussr/tj/law/tc_en_20250514.txt`, `tc_tj_20250514.txt`; sha256 in `law/SOURCES.tsv`).
* **art. 264 (1)**: "1) standard rate - 15 percent; 2) reduced rate … construction works, hotel services and catering
  services - 7 percent and sale of agricultural products of domestic production …, training services and … medical
  services in sanatoriums and resorts … - 5 percent; 3) zero rate".
* **art. 245 (1)**: a VAT payer is "a person whose total income for a period not exceeding 12 full consecutive
  calendar months exceeds 1.0 million somoni".
* **art. 397 (4)** (transitional provisions): "Rates of value added tax established by paragraph 1) of part 1 of
  Article 264 of this Code for taxable operations and taxable importation shall be established from January 1, 2024 to
  December 31, 2026 - 14 percent and from January 1, 2027 - 13 percent": the 2025 standard rate is 14 % (FT review
  2026-11-21; the model had 15 %).
* **art. 251 (2)** exempt: 1) the sale or lease of real property (newly built dwellings, hotels and business premises
  excepted: residential rent is exempt); 2) financial services; 5) medical services of state institutions; 6)
  education by budget-financed institutions.
* **art. 285 (1)**: excise rates "shall be established by the Government"; (4) electric communication 7 % (not
  modelled: the base excludes VAT).
-/

namespace TjGlobal.Consumption
open TaxKernel TaxKernel.Global

private def vat : Vat :=
  { name := "Андози арзиши иловашуда (НДС)", standard := 1400, reduced := 700, reduced2 := 500,
    threshold := 1000000,
    classOf := fun gd => match gd with
      | .restaurants | .hotels => .reduced
      | .rent | .financial => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
private theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Tax Code art. 264 (1), art. 397 (4) (14 % in 2024-2026; 7 % hotels and catering), art. 245 (1) (1.0 million somoni), art. 251 (2) 1), 2), 5), 6)"

private def registered (g : CanonGlobal) : Bool :=
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  TaxKernel.K.«vatRegistered».bool company || company.getObjValD TaxKernel.K.«consumptionTaxRegistered».name == .bool true

private def unclassified (good : Good) : Bool := good == .health || good == .education

private def serviceRecord (raw : Lean.Json) (withCategory : Bool) : Bool :=
  ["health", "education"].contains (TaxKernel.K.«good».str raw) ||
    (withCategory && ["healthService", "educationService"].contains (TaxKernel.K.«supplyCategory».str raw))

private def zeroAmount (raw : Lean.Json) (key : String) : Bool :=
  (raw.getObjValD key).getNum?.toOption.any (fun value => value.mantissa == 0)

private def unresolvedService (raw : Lean.Json) (key : String) (withCategory : Bool) : Bool :=
  serviceRecord raw withCategory && (!zeroAmount raw key ||
    (withCategory && (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk && !zeroAmount raw "consumptionTaxBase"))

private def vatIncomplete (g : CanonGlobal) : Bool :=
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  g.consumption.any (fun line => line.amount > 0 && unclassified line.good) ||
    (TaxKernel.K.«consumption».arr g.raw).any (fun raw => unresolvedService raw "amount" true) ||
    (g.entity == .company && !g.company.sales.isEmpty &&
      (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0)) &&
      (g.company.sales.any (fun line => line.net != 0 && unclassified line.good) ||
       g.company.inputs.any (fun line => line.net != 0 && unclassified line.good) ||
       (TaxKernel.K.«sales».arr company).any (fun raw => unresolvedService raw "net" true) ||
       (TaxKernel.K.«inputs».arr company).any (fun raw => unresolvedService raw "net" false)))

private def supplyCharge (g : CanonGlobal) : Charge :=
  if registered g && g.company.turnover >= 0 && g.company.turnover <= vat.threshold then
    ({ vat with threshold := -1 } : Vat).businessCharge g.company
      (vatStatute ++ "; art. 245 (1), (3), (6), (8): effective VAT registration for these supplies from the certificate date")
  else vat.businessCharge g.company vatStatute

private def zeroLine (raw : Lean.Json) (permitted : List String) : Bool :=
  match raw.getObj? with
  | .error _ => false
  | .ok fields => fields.isEmpty ||
      (((raw.getObjVal? TaxKernel.K.«net».name >>= Lean.Json.getNum?).toOption.map (·.mantissa)) == some 0 &&
       fields.toList.all (fun field => permitted.contains field.1))

private def cateringLine (raw : Lean.Json) : Bool :=
  TaxKernel.K.«supplyCategory».str raw == "catering" &&
    ["other", "food", "restaurants"].contains (TaxKernel.K.«good».str raw "other")

private def ordinaryBaseLine (raw : Lean.Json) : Bool :=
  ["other", "clothing"].contains (TaxKernel.K.«good».str raw) && !(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk &&
    (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk && raw.getObjValD TaxKernel.K.«export».name != .bool true

private def serviceDateKnown (g : CanonGlobal) (raw : Lean.Json) : Bool := Id.run do
  let some date := ((raw.getObjVal? TaxKernel.K.«date».name).toOption.getD (g.raw.getObjValD TaxKernel.K.«date».name)).getStr?.toOption | return false
  let some (year, month, day) := isoYmd? date | return false
  return (date.splitOn "-").map String.length == [4, 2, 2] && year == (g.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption.getD g.year && dayOrd year month day >= 20250514

private def domesticOrAbsent (raw : Lean.Json) : Bool :=
  (raw.getObjVal? TaxKernel.K.«export».name).toOption.all (· == .bool false)

private def noServiceCredit (g : CanonGlobal) : Bool := Id.run do
  if !g.company.inputs.all (fun line => line.net == 0) then return false
  let .ok entries := (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«inputs».name | return true
  let .ok rows := entries.getArr? | return false
  return rows.all fun raw => zeroLine raw ["net", "good", "date", "export"] && domesticOrAbsent raw &&
    (raw.getObjVal? TaxKernel.K.«good».name).toOption.all (fun good => good == .str "other" || good == .str "clothing") &&
    (!(raw.getObjVal? TaxKernel.K.«date».name).isOk || serviceDateKnown g raw)

private def knownZeroServiceSale (g : CanonGlobal) (raw : Lean.Json) : Bool := Id.run do
  if !serviceRecord raw true || !zeroAmount raw "net" || !zeroAmount raw "consumptionTaxBase" then return false
  if !noServiceCredit g || !domesticOrAbsent raw || !(raw.getObj?.toOption.any (fun fields => fields.toList.all fun field =>
      ["good", "net", "supplyCategory", "consumptionTaxBase", "date", "export"].contains field.1)) then return false
  let category := TaxKernel.K.«supplyCategory».str raw
  let good := TaxKernel.K.«good».str raw "other"
  if !((category == "healthService" && (good == "health" || good == "other")) ||
       (category == "educationService" && (good == "education" || good == "other")) ||
       (!(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk && (good == "health" || good == "education"))) then return false
  return serviceDateKnown g raw

private def missingSaleValue (g : CanonGlobal) : Bool :=
  (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0)) &&
    (g.company.sales.zip (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList).any (fun (line, raw) =>
      line.net == 0 && !((raw.getObjValD TaxKernel.K.«net».name).getNum?.toOption.any (fun number => number.mantissa != 0)) &&
      !line.exported && vat.rateOf line.good != 0 && !zeroLine raw ["net"] && !knownZeroServiceSale g raw &&
      !(((line.good == .restaurants && cateringLine raw) || ordinaryBaseLine raw) &&
        (raw.getObjValD TaxKernel.K.«consumptionTaxBase».name).getInt?.toOption == some 0))

private def monthlyOutput? (stamped : List ((Nat × Int) × Int)) (scale : Int) : Option Int := do
  let groups := (stamped.map Prod.fst).eraseDups
  let scaled := groups.map fun group => group.2 * isum ((stamped.filter (fun row => row.1 == group)).map Prod.snd)
  let divisor := BP * scale
  guard (scaled.all (fun value => value % divisor == 0))
  return isum (scaled.map (fun value => value / divisor))

private def saleDate? (g : CanonGlobal) (raw : Lean.Json) : Option String :=
  match raw.getObjVal? TaxKernel.K.«date».name with
  | .ok value => value.getStr?.toOption
  | .error _ => (g.raw.getObjValD TaxKernel.K.«date».name).getStr?.toOption

private def exactSalesTax? (g : CanonGlobal) : Option Int := do
  guard (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0))
  guard (g.company.sales.length > 1 && g.company.sales.all (fun line => line.net >= 0))
  let rawSales := (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  guard (rawSales.length == g.company.sales.length)
  let pairs := g.company.sales.zip rawSales
  let stamped ← (pairs.filter (fun row => row.1.net > 0)).mapM fun (line, raw) => do
    let date ← saleDate? g raw
    let (year, month, _) ← isoYmd? date
    guard (year == g.year)
    let rate := if line.exported then 0 else vat.rateOf line.good
    return ((month, rate), line.net)
  monthlyOutput? stamped 1

private def fractionalNet (raw : Lean.Json) : Bool :=
  (raw.getObjValD TaxKernel.K.«net».name).getNum?.toOption.any (fun value => value.exponent > 0 && value.mantissa % (10 : Int)^value.exponent != 0)

private def fractionalSales? (g : CanonGlobal) (rawSales : List Lean.Json) : Option (Int × Int) := do
  guard (rawSales.length == g.company.sales.length)
  let mut stamped := []
  for (line, raw) in g.company.sales.zip rawSales do
    if zeroLine raw ["net"] then continue
    let fields ← raw.getObj?.toOption
    guard (fields.toList.all fun field => ["net", "good", "date", "export", "consumptionTaxTreatment"].contains field.1)
    let kind := TaxKernel.K.«good».str raw "other"
    guard (["other", "clothing", "restaurants", "hotels"].contains kind && line.good == Good.ofString kind)
    if let .ok good := raw.getObjVal? TaxKernel.K.«good».name then guard (good.getStr?.isOk)
    if let .ok exported := raw.getObjVal? TaxKernel.K.«export».name then guard (exported == .bool false)
    let rate := vat.rateOf line.good
    if let .ok treatment := raw.getObjVal? TaxKernel.K.«consumptionTaxTreatment».name then
      guard (treatment == .str (if rate == vat.standard then "standard" else "lower1"))
    let cash ← (raw.getObjValD TaxKernel.K.«net».name).getNum?.toOption
    let divisor := (10 : Int)^cash.exponent
    let scaled := cash.mantissa * 100
    guard (scaled > 0 && scaled % divisor == 0)
    let date ← saleDate? g raw
    let (year, month, day) ← isoYmd? date
    let selected := (g.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption.getD g.year
    guard ((date.splitOn "-").map String.length == [4, 2, 2] && year == selected && dayOrd year month day >= 20250514)
    stamped := ((month, rate), scaled / divisor) :: stamped
  let total := isum (stamped.map Prod.snd)
  guard (total % 100 == 0)
  let output ← monthlyOutput? stamped 100
  return (total / 100, output)

private def producerRecord (raw : Lean.Json) : Bool := TaxKernel.K.«supplyCategory».str raw == "producerFarmProduce"

private def classifiedExemptGoods (raw : Lean.Json) : Bool :=
  ["clothing", "other"].contains (TaxKernel.K.«good».str raw) && !(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk &&
    raw.getObjValD TaxKernel.K.«consumptionTaxTreatment».name == .str "exempt"

private def exemptDateKnown (g : CanonGlobal) (raw : Lean.Json) : Bool := Id.run do
  let year := (g.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption.getD g.year
  if year != 2025 && year != 2026 then return false
  if (raw.getObjVal? TaxKernel.K.«date».name).isOk || (g.raw.getObjVal? TaxKernel.K.«date».name).isOk then
    return serviceDateKnown g raw && (!(g.raw.getObjVal? TaxKernel.K.«date».name).isOk || serviceDateKnown g (.mkObj []))
  return year == 2026

private def exemptReceiptKnown (g : CanonGlobal) (raw : Lean.Json) (amount : Int) : Bool :=
  exemptDateKnown g raw && amount >= 0 && (raw.getObjValD TaxKernel.K.«amount».name).getInt?.toOption == some amount &&
    (!(raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk || zeroAmount raw "consumptionTaxBase") &&
    (raw.getObjVal? TaxKernel.K.«imported».name).toOption.all (fun value => value.getBool?.isOk) &&
    (raw.getObjVal? TaxKernel.K.«customsValue».name).toOption.all (fun value => raw.getObjValD TaxKernel.K.«imported».name == .bool true &&
      value.getNum?.toOption.any (fun number => number.mantissa >= 0)) &&
    (raw.getObjVal? TaxKernel.K.«origin».name).toOption.all (fun value => value.getStr?.toOption.any (fun name => !name.isEmpty)) &&
    raw.getObj?.toOption.any (fun fields => fields.toList.all (fun field =>
      ["good", "amount", "date", "origin", "imported", "customsValue", "consumptionTaxTreatment", "consumptionTaxBase"].contains field.1))

private def retailBasket? (g : CanonGlobal) : Option (List Charge) := do
  if g.consumption.isEmpty then return []
  let rawBasket := (TaxKernel.K.«consumption».arr g.raw).toList
  let producer := rawBasket.any producerRecord
  let exempt := rawBasket.any classifiedExemptGoods
  if !producer && !exempt then
    return [vat.basketCharge g.consumption vatStatute]
  guard (rawBasket.length == g.consumption.length)
  let amounts ← (g.consumption.zip rawBasket).mapM fun (line, raw) => do
    if classifiedExemptGoods raw then
      guard (exemptReceiptKnown g raw line.amount)
      return 0
    if !producerRecord raw then return vat.embedded line
    let fields ← raw.getObj?.toOption
    guard (fields.toList.all fun field => ["good", "amount", "date", "supplyCategory", "origin", "imported", "consumptionTaxTreatment", "consumptionTaxBase"].contains field.1)
    if line.amount == 0 && (raw.getObjValD TaxKernel.K.«amount».name).getInt?.toOption == some 0 && TaxKernel.K.«good».str raw == "food" &&
        fields.toList.all (fun field => ["good", "amount", "supplyCategory"].contains field.1) then return 0
    guard (TaxKernel.K.«good».str raw == "food" && line.good == .food && line.amount >= 0 &&
      (raw.getObjValD TaxKernel.K.«amount».name).getInt?.toOption == some line.amount && ["TJ", "domestic"].contains (TaxKernel.K.«origin».str raw))
    if let .ok imported := raw.getObjVal? TaxKernel.K.«imported».name then guard (imported == .bool false)
    let date ← saleDate? g raw
    let (year, month, day) ← isoYmd? date
    guard ((date.splitOn "-").map String.length == [4, 2, 2] && year == (g.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption.getD g.year && dayOrd year month day >= 20250514)
    let treatment := TaxKernel.K.«consumptionTaxTreatment».str raw
    guard (treatment == "lower2" || treatment == "exempt")
    let rate := if treatment == "lower2" then vat.reduced2 else 0
    if let .ok base := raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name then
      let taxable ← base.getInt?.toOption
      guard (if rate == 0 then taxable == 0 else taxable >= 0 && line.amount * BP == taxable * (BP + rate))
    guard (line.amount * rate % (BP + rate) == 0)
    return line.amount * rate / (BP + rate)
  return [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => isum amounts) (eventTag := some .basket) (bearer := .consumer)
    (statute := vatStatute ++ (if producer then "; Tax Code arts. 264(1)(2), 382(3), 383: domestic producer food receipt, taxable 5% or legally exempt treatment; 2025 and 2026" else "") ++
      (if exempt then "; Tax Code art. 251(1): no embedded VAT on this exempt supply or import; a subsequent domestic sale is a separate transaction" else ""))]

private def pricedVatResult (g : CanonGlobal) : List Charge × List String :=
  if vatIncomplete g then
    ([], ["5111 VAT total not computed: health or education category does not identify provider and service type (Tax Code arts. 251(2)(5)-(6), 264(1)(2), 266)"])
  else
    let classified := retailBasket? g
    if classified.isNone && (TaxKernel.K.«consumption».arr g.raw).any classifiedExemptGoods then
      ([], ["5111 VAT basket not computed: establish the exempt transaction, purchase value, date and consistency with the stated tax base; other classified receipts may require additional facts (Tax Code arts. 248, 251, 264)"]) else
    if classified.isNone then ([], ["5111 VAT total not computed: establish the origin of the producer's food, domestic sale rather than import, applicable supplier regime and treatment, and the inclusive receipt value (Tax Code arts. 248, 264(1)(2), 382-383)"]) else
    let basket := classified.getD []
    if g.entity != .company || g.company.sales.isEmpty then (basket, []) else
    if ((registered g && g.company.turnover >= 0) || g.company.turnover > vat.threshold) &&
        (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => producerRecord raw && raw.getObjValD TaxKernel.K.«export».name != .bool true) then
      ([], ["5111 VAT total not computed: a producer sale requires domestic production, the supplier's agricultural or general regime and any import or processing treatment (Tax Code arts. 264(1)(2), 382-383)"]) else
    let balance := supplyCharge g
    let hasInputs := !(TaxKernel.K.«inputs».arr (g.raw.getObjValD TaxKernel.K.«company».name)).all
      (fun raw => zeroLine raw ["net", "good", "date", "export"])
    let potentialCredit := (g.company.inputs.zip (TaxKernel.K.«inputs».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList).any (fun (line, raw) =>
      !(zeroLine raw ["net", "good", "date", "export", "supplyCategory"]) &&
      !(line.net > 0 && line.good == .rent && TaxKernel.K.«supplyCategory».str raw == "residentialLease"))
    if potentialCredit && (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0)) &&
        g.company.sales.any (fun line => line.net > 0 && !line.exported && line.good == .financial) &&
        g.company.sales.any (fun line => line.net > 0 && (line.exported || vat.rateOf line.good != 0)) then
      -- Tax Code art. 266 (7), art. 268 (2)-(3): a taxpayer with taxable and exempt operations in one reporting period
      -- credits input VAT by the proportional method, by the share of taxable operations in all operations of the
      -- period. `company.vatUniformMonthlyShares` true states that the yearly sales and inputs of the line fall in
      -- every reporting month in the same proportions, so the yearly share is each month's share.
      (if TaxKernel.K.«vatUniformMonthlyShares».bool (g.raw.getObjValD TaxKernel.K.«company».name) then
        (basket ++ [({ vat with attributeInputs := false, threshold := -1 } : Vat).businessCharge g.company
          (vatStatute ++ "; arts. 266 (7), 268 (2)-(3): input VAT credited by the share of taxable operations in all operations (the same share stated for every reporting month)")], [])
      else
        ([], ["5111 VAT total not computed: for financial and other supplies, establish which operations are exempt and the eligible invoice VAT received in each reporting month. The taxable share of that month's operations determines the credit, not an annual rounded percentage (Tax Code arts. 251(2)(2), 265, 266(3)-(7), 268, 273)"]))
    else
    let exact := exactSalesTax? g
    let rawSales := (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
    let fractional := rawSales.any fractionalNet
    if missingSaleValue g then
      let subtotal := if fractional then none else exact.map (fun amount => s!"output VAT on the priced sales is {amount} TJS; ")
      ([], ["5111 VAT total not computed: " ++ subtotal.getD "" ++ "a zero-priced or unspecified sale needs its taxable value, and any input credit is separate (Tax Code arts. 248, 264-266)"])
    else if (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0)) &&
        rawSales.any (fun raw => fractionalNet raw && !TaxKernel.K.«export».bool raw &&
          ["other", "clothing", "restaurants", "hotels"].contains (TaxKernel.K.«good».str raw "other")) then
      match fractionalSales? g rawSales with
      | none => ([], ["5111 VAT total not computed: fractional consideration requires identified domestic sales and exact monthly amounts by rate, representable in whole somoni without an assumed rounding convention (Tax Code arts. 248, 264(6)-(7), 273)"])
      | some (base, amount) =>
        if hasInputs then ([], [s!"5111 VAT total not computed: output VAT on the dated sales is {amount} TJS; eligible input VAT and its reporting month are not established (Tax Code arts. 265-266, 273)"]) else
        let due := charge .vat balance.tax base id (fun _ => amount) (event := balance.event) (bearer := balance.bearer)
          (statute := balance.statute ++ "; arts. 248, 264(6)-(7), 273: exact net consideration by calendar month and rate")
        (basket ++ [due], [])
    else if let some amount := exact.filter (fun amount => !hasInputs || amount != vat.outputTax g.company.sales) then
      if fractional && amount != vat.outputTax g.company.sales then
        ([], ["5111 VAT total not computed: whole-unit sale amounts do not establish the exact monthly output on fractional consideration (Tax Code arts. 248, 264(6)-(7), 273)"])
      else if hasInputs then
        ([], [s!"5111 VAT total not computed: output VAT on the dated sales is {amount} TJS; the creditable invoice amount and its reporting month are not established by the purchase lines (Tax Code arts. 265-266, 273)"])
      else
      if amount == balance.due then (basket ++ [balance], []) else
      let due := charge .vat balance.tax balance.base id (fun _ => amount)
        (event := balance.event) (bearer := balance.bearer)
        (statute := balance.statute ++ "; arts. 264(6)-(7), 273: total taxable sales by calendar month and rate")
      (basket ++ [due], [])
    else
    if balance.due >= 0 then (basket ++ [balance], [])
    else if g.company.sales.any (fun line => line.net < 0) || g.company.inputs.any (fun line => line.net < 0) then
      ([], ["5111 VAT total not computed: a negative balance with signed adjustments needs the original period and corrective invoice (Tax Code arts. 249, 265, 267)"])
    else
      let outputTax := vat.outputTax g.company.sales
      let payable := charge .vat balance.tax balance.base id (fun _ => outputTax)
        (credit := outputTax) (event := balance.event) (bearer := balance.bearer)
        (statute := balance.statute ++ "; art. 265(1): positive difference payable for the represented period")
      (basket ++ [payable], [s!"5111: excess input VAT {-balance.due} TJS for the represented period; subsequent offsets and any cash refund are not computed (Tax Code arts. 273-274)"])

private def policyRecord (raw : Lean.Json) : Bool :=
  TaxKernel.K.«good».str raw == "insurance" || TaxKernel.K.«supplyCategory».str raw == "healthInsurance"

private def policyGood? (g : CanonGlobal) (raw : Lean.Json) (good : Good) (amount : Int) (key : String) : Option Good := do
  if !policyRecord raw then return good
  guard ((raw.getObjVal? key >>= Lean.Json.getInt?).toOption == some amount && amount >= 0)
  guard (good == .insurance || good == .other)
  let fields ← raw.getObj?.toOption
  guard (fields.toList.all fun field => [key, "good", "date", "supplyCategory", "consumptionTaxTreatment", "consumptionTaxBase", "export"].contains field.1)
  if let .ok category := raw.getObjVal? TaxKernel.K.«supplyCategory».name then
    guard (category == .str "healthInsurance" || category == .str "financialService")
  if let .ok exported := raw.getObjVal? TaxKernel.K.«export».name then guard (exported == .bool false)
  if let .ok stamp := raw.getObjVal? TaxKernel.K.«date».name then
    let date ← stamp.getStr?.toOption
    let (year, _, _) ← isoYmd? date
    let selected := ((g.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption).getD g.year
    guard (date.length == 10 && year == selected)
  let treatment := TaxKernel.K.«consumptionTaxTreatment».str raw
  if amount == 0 && !(raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk then return good
  guard (treatment == "standard" || treatment == "exempt")
  if let .ok base := raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name then
    let taxable ← base.getInt?.toOption
    guard (if treatment == "exempt" then taxable == 0 else if key == "net" then taxable == amount else taxable * (BP + vat.standard) == amount * BP)
  return if treatment == "exempt" then .financial else .other

private def policyVat? (g : CanonGlobal) : Option (List Charge × List String) := do
  let rawBasket := (TaxKernel.K.«consumption».arr g.raw).toList
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let rawSales := (TaxKernel.K.«sales».arr company).toList
  let rawInputs := (TaxKernel.K.«inputs».arr company).toList
  let active := g.entity == .company && !g.company.sales.isEmpty &&
    (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0))
  let policyBusiness := active && (rawSales.any policyRecord || (!g.company.inputs.isEmpty && rawInputs.any policyRecord))
  if !rawBasket.any policyRecord && !policyBusiness then return pricedVatResult g
  guard (g.consumption.length == rawBasket.length)
  let basket ← (g.consumption.zip rawBasket).mapM fun (line, raw) => do
    let good ← policyGood? g raw line.good line.amount "amount"
    return { line with good }
  if !policyBusiness then return pricedVatResult { g with consumption := basket }
  guard (g.company.sales.length == rawSales.length)
  let supplied ← (g.company.sales.zip rawSales).mapM fun (line, raw) => do
    let good ← policyGood? g raw line.good line.net "net"
    return { line with good }
  let material := (g.company.sales.zip rawSales).any (fun (line, raw) => policyRecord raw && line.net != 0)
  if !g.company.inputs.isEmpty then
    guard (g.company.inputs.length == rawInputs.length)
    guard (rawInputs.all fun raw => (!material && !policyRecord raw) || zeroLine raw ["net", "good", "date", "export", "supplyCategory"])
  return pricedVatResult { g with consumption := basket, company := { g.company with sales := supplied } }

private def classifiedVatResult (g : CanonGlobal) : List Charge × List String :=
  (policyVat? g).getD ([], ["5111 VAT total not computed: establish the treatment of the particular domestic insurance operation or other service, its supplier and taxable base, and any eligible input VAT. Neither a policy document nor the supplier's sector establishes these facts (Tax Code arts. 2(28), 248, 251(2)(2), 264-266, 397(4))"])

private def leaseRecord (raw : Lean.Json) : Bool :=
  TaxKernel.K.«good».str raw == "rent" || ["commercialLease", "commercialLeaseOpted", "residentialLease"].contains (TaxKernel.K.«supplyCategory».str raw)

private def leaseGood? (g : CanonGlobal) (raw : Lean.Json) (good : Good) (amount : Int) (key : String) : Option Good := do
  if !leaseRecord raw then return good
  guard ((raw.getObjVal? key >>= Lean.Json.getInt?).toOption == some amount)
  let fields ← raw.getObj?.toOption
  guard (fields.toList.all fun field => [key, "good", "date", "supplyCategory", "export", "goingConcern", "consumptionTaxTreatment", "consumptionTaxBase", "premisesOccupancy"].contains field.1)
  if amount == 0 && TaxKernel.K.«supplyCategory».str raw != "commercialLease" then return good
  guard (amount > 0)
  if let .ok kind := raw.getObjVal? TaxKernel.K.«good».name then
    guard (kind.getStr?.toOption == some "rent" || kind.getStr?.toOption == some "other")
  let category := TaxKernel.K.«supplyCategory».str raw
  guard (category == "commercialLease" || category == "residentialLease")
  let commercial := category == "commercialLease"
  if commercial then
    let base ← (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name >>= Lean.Json.getInt?).toOption
    guard (base > 0 && (if key == "net" then base >= amount && base * vat.standard % BP == 0 else base * (BP + vat.standard) == amount * BP))
  else if let .ok base := raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name then guard (base.getInt?.toOption == some 0)
  if let .ok treatment := raw.getObjVal? TaxKernel.K.«consumptionTaxTreatment».name then
    guard (treatment.getStr?.toOption == some (if commercial then "standard" else "exempt"))
  guard (["export", "goingConcern"].all fun flag => !(raw.getObjVal? flag).isOk || (raw.getObjVal? flag >>= Lean.Json.getBool?).toOption == some false)
  if let .ok premises := raw.getObjVal? TaxKernel.K.«premisesOccupancy».name then
    let facts ← premises.getObj?.toOption
    guard (facts.toList.all fun fact => fact.1 == "situs" || fact.1 == "individualResides")
    if let .ok situs := premises.getObjVal? TaxKernel.K.«situs».name then guard (situs.getStr?.toOption == some "TJ")
    if let .ok use := premises.getObjVal? TaxKernel.K.«individualResides».name then guard (use.getBool?.toOption == some (!commercial))
  if let some rawDate := (raw.getObjVal? TaxKernel.K.«date».name).toOption.orElse (fun _ => (g.raw.getObjVal? TaxKernel.K.«date».name).toOption) then
    let date ← rawDate.getStr?.toOption
    let (year, month, day) ← isoYmd? date
    let eventYear ← match g.raw.getObjVal? TaxKernel.K.«date».name with
      | .error _ => some g.year
      | .ok event => do
        let stamp ← event.getStr?.toOption
        let (eventYear, _, _) ← isoYmd? stamp
        guard (stamp.length == 10)
        pure eventYear
    guard (date.length == 10 && year == eventYear && year <= 2026 && dayOrd year month day >= 20250514)
  return if commercial then .other else .rent

private def leaseVat? (g : CanonGlobal) : Option (List Charge × List String) := do
  let rawBasket := (TaxKernel.K.«consumption».arr g.raw).toList
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let active := g.entity == .company && !g.company.sales.isEmpty &&
    (g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0))
  let sales := g.company.sales.zip (TaxKernel.K.«sales».arr company).toList
  let inputs := g.company.inputs.zip (TaxKernel.K.«inputs».arr company).toList
  let leaseBusiness := active && (sales ++ inputs).any (fun (_, raw) => leaseRecord raw)
  if !leaseBusiness && !rawBasket.any leaseRecord then return classifiedVatResult g
  guard (g.consumption.length == rawBasket.length)
  let basket ← (g.consumption.zip rawBasket).mapM fun (line, raw) => do
    let good ← leaseGood? g raw line.good line.amount "amount"
    return { line with good }
  if !leaseBusiness then return classifiedVatResult { g with consumption := basket }
  guard (sales.length == g.company.sales.length && inputs.length == g.company.inputs.length)
  let classify := fun (line : Supply) (raw : Lean.Json) => do
    let good ← leaseGood? g raw line.good line.net "net"
    return { line with good }
  let supplied ← sales.mapM fun (line, raw) => do
    let supply ← classify line raw
    if TaxKernel.K.«supplyCategory».str raw == "commercialLease" then
      return { supply with net := (raw.getObjValD TaxKernel.K.«consumptionTaxBase».name).getInt?.toOption.getD supply.net }
    return supply
  let bought ← inputs.mapM fun (line, raw) => classify line raw
  let material := (sales ++ inputs).any (fun (line, raw) => leaseRecord raw && line.net != 0)
  if material then
    guard ((sales ++ inputs).all fun (line, _) => line.net >= 0)
    guard (sales.all fun (line, raw) => line.net > 0 || zeroLine raw ["net", "date", "good", "supplyCategory", "export"])
    let onlyResidential := sales.any (fun (line, _) => line.net > 0) && sales.all (fun (line, raw) =>
      (line.net > 0 && TaxKernel.K.«supplyCategory».str raw == "residentialLease") || zeroLine raw ["net", "date", "good", "supplyCategory"])
    let noCredit := inputs.all (fun (line, raw) =>
      (line.net > 0 && TaxKernel.K.«supplyCategory».str raw == "residentialLease") || zeroLine raw ["net", "date", "good", "export", "supplyCategory"])
    let policySales := sales.any (fun (line, raw) => line.net > 0 && policyRecord raw)
    let domesticRents := inputs.any (fun (line, _) => line.net > 0) && inputs.all (fun (line, raw) =>
      (line.net > 0 && ["residentialLease", "commercialLease"].contains (TaxKernel.K.«supplyCategory».str raw) &&
       TaxKernel.K.«situs».str (raw.getObjValD TaxKernel.K.«premisesOccupancy».name) == "TJ") || zeroLine raw ["net", "date", "good", "export", "supplyCategory"])
    if policySales && domesticRents then
      let simple := company.getObj?.toOption.any (fun fields => fields.toList.all fun field =>
        ["turnover", "profit", "sales", "inputs", "vatRegistered", "resident", "sector"].contains field.1 ||
        (field.1 == "consumptionTaxRegistered" && field.2.getBool?.isOk) ||
        (["paymentsAbroad", "flags"].contains field.1 && field.2 == .arr #[]) ||
        (field.1 == "payroll" && field.2 == Lean.toJson (0 : Int))) &&
        g.raw.getObj?.toOption.any (fun fields => fields.toList.all fun field =>
          ["schema", "year", "date", "id", "entity", "country", "company", "resident", "household", "consumption"].contains field.1 ||
          (["assets", "vehicles", "documents", "transfers", "disposals"].contains field.1 && field.2 == .arr #[]))
      let onlyExempt := g.company.turnover == isum (sales.map fun (line, _) => line.net) && sales.all (fun (line, raw) =>
        (line.net > 0 && policyRecord raw && (policyGood? g raw line.good line.net "net") == some .financial) ||
        zeroLine raw ["net", "date", "good", "export", "supplyCategory"])
      if simple && (noCredit || onlyExempt) then
        return classifiedVatResult { g with consumption := basket, company := { g.company with sales := supplied, inputs := [] } }
    if !onlyResidential && !noCredit then
      return ([], ["5111 VAT total not computed: the lease and other supplies require the eligible invoice credit for each reporting month; taxable and exempt operations are apportioned within that month (Tax Code arts. 265-266, 268, 273)"])
    if onlyResidential then return classifiedVatResult { g with consumption := basket, company := { g.company with sales := supplied, inputs := [] } }
  return classifiedVatResult { g with consumption := basket, company := { g.company with sales := supplied, inputs := bought } }

private def supplyValue? (entity : CanonGlobal) (raw : Lean.Json) (good : Good) (value : Int) (key : String) : Option (Good × Int) := do
  let catering := cateringLine raw
  if !catering && !(key == "net" && ordinaryBaseLine raw) then return (good, value)
  guard (value >= 0 && (raw.getObjValD key).getInt?.toOption == some value)
  let fields ← raw.getObj?.toOption
  guard (fields.toList.all fun field => [key, "good", "date", "export", "supplyCategory", "consumptionTaxTreatment", "consumptionTaxBase"].contains field.1)
  if let .ok declared := raw.getObjVal? TaxKernel.K.«good».name then guard (declared.getStr?.isOk)
  if let .ok exported := raw.getObjVal? TaxKernel.K.«export».name then guard (exported == .bool false)
  if let .ok treatment := raw.getObjVal? TaxKernel.K.«consumptionTaxTreatment».name then guard (treatment == .str (if catering then "lower1" else "standard"))
  let effective ← match (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).toOption with
    | some base => do
      let amount ← base.getInt?.toOption
      if key == "net" then
        guard (amount > 0 || (amount == 0 && value == 0))
        pure amount
      else
        guard (value * BP == amount * (BP + vat.reduced))
        pure value
    | none => do
      guard (key != "net" || value > 0)
      pure value
  for stamp in [(entity.raw.getObjVal? TaxKernel.K.«date».name).toOption, (raw.getObjVal? TaxKernel.K.«date».name).toOption].filterMap id do
    let date ← stamp.getStr?.toOption
    let (year, month, day) ← isoYmd? date
    guard ((date.splitOn "-").map String.length == [4, 2, 2] && year == (entity.raw.getObjValD TaxKernel.K.«year».name).getNat?.toOption.getD entity.year && dayOrd year month day >= 20250514)
  return (if catering then .restaurants else good, effective)

private def valuedEntity? (entity : CanonGlobal) : Option CanonGlobal := do
  let rawBasket := (TaxKernel.K.«consumption».arr entity.raw).toList
  let rawCompany := entity.raw.getObjValD TaxKernel.K.«company».name
  let rawSales := (TaxKernel.K.«sales».arr rawCompany).toList
  let active := entity.entity == .company && (entity.company.turnover > vat.threshold || (registered entity && entity.company.turnover >= 0))
  let business := active && rawSales.any (fun raw => cateringLine raw || ordinaryBaseLine raw)
  if !business && !rawBasket.any cateringLine then return entity
  guard (rawBasket.length == entity.consumption.length)
  let basket ← (entity.consumption.zip rawBasket).mapM fun (line, raw) => do
    let (good, amount) ← supplyValue? entity raw line.good line.amount "amount"
    return { line with good, amount }
  if !business then return { entity with consumption := basket }
  guard (rawSales.length == entity.company.sales.length && (TaxKernel.K.«inputs».arr rawCompany).all (fun raw => zeroLine raw ["net", "good", "date", "export"]))
  let sales ← (entity.company.sales.zip rawSales).mapM fun (line, raw) => do
    let (good, net) ← supplyValue? entity raw line.good line.net "net"
    return { line with good, net }
  return { entity with consumption := basket, company := { entity.company with sales } }

private def domesticVatResult (g : CanonGlobal) : List Charge × List String :=
  match valuedEntity? g with
  | none => if (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any ordinaryBaseLine then
      ([], ["5111 VAT total not computed: establish domestic supply classification, consideration, statutory taxable value and any eligible invoice credit (Tax Code arts. 246, 248-249, 251, 264-266, 397(4))"])
    else ([], ["5111 VAT total not computed: establish domestic catering service, applicable treatment, net or inclusive consideration and any separately eligible input tax (Tax Code arts. 248, 258, 264(1)(2), 266)"])
  | some entity => (leaseVat? entity).getD ([], ["5111 VAT total not computed: establish domestic premises, private residential or business use, ordinary lease rather than a transfer, and the statutory rental base including any minimum, date and treatment (Tax Code arts. 21(12), 245, 247-248, 251(2)(1), 264, 397(4))"])

private def exportedService (raw : Lean.Json) : Bool := TaxKernel.K.«supplyCategory».str raw == "exportedService"

private def goodsExport (raw : Lean.Json) : Bool :=
  TaxKernel.K.«supplyCategory».str raw == "exportedGoods" ||
    (!(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk && raw.getObjValD TaxKernel.K.«export».name == .bool true && raw.getObjValD TaxKernel.K.«good».name == .str "clothing")

private def unidentifiedExport (raw : Lean.Json) : Bool :=
  !(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk && raw.getObjValD TaxKernel.K.«export».name == .bool true &&
    ((raw.getObjVal? TaxKernel.K.«good».name).toOption.all (· == .str "other"))

private def outboundBase? (g : CanonGlobal) (raw : Lean.Json) : Option ((Nat × Int) × Int) := do
  let fields ← raw.getObj?.toOption
  let goods := goodsExport raw
  let unknown := unidentifiedExport raw
  guard (fields.toList.all fun field => ["net", "good", "date", "export", "supplyCategory", "consumptionTaxTreatment", "consumptionTaxBase"].contains field.1 ||
    (goods && field == ("goodsReimported", .bool false)))
  guard (serviceDateKnown g raw && (!(g.raw.getObjVal? TaxKernel.K.«date».name).isOk || serviceDateKnown g (.mkObj [])))
  let date ← saleDate? g raw
  let (_, month, _) ← isoYmd? date
  let service := exportedService raw
  if service || goods || unknown then
    guard ((raw.getObjVal? TaxKernel.K.«export».name).toOption.all (· == .bool true))
  else
    guard (!(raw.getObjVal? TaxKernel.K.«supplyCategory».name).isOk && domesticOrAbsent raw)
  if let .ok good := raw.getObjVal? TaxKernel.K.«good».name then
    guard (good == .str "other" || good == .str (if service then "transport" else "clothing"))
  let price ← (raw.getObjValD TaxKernel.K.«net».name).getInt?.toOption
  guard (price >= 0)
  let stated := (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).toOption
  let treatment ← match raw.getObjVal? TaxKernel.K.«consumptionTaxTreatment».name with
    | .ok value => value.getStr?.toOption
    | .error _ => if service then none else if goods || unknown then some "" else some "standard"
  if (goods || unknown) && treatment == "" && !(raw.getObjVal? TaxKernel.K.«consumptionTaxTreatment».name).isOk && price == 0 && zeroAmount raw "consumptionTaxBase" then
    return ((month, 0), 0)
  if treatment == "standard" || (goods && treatment == "zero") then
    guard (price > 0 || stated.isSome)
    let taxable ← (stated.getD (raw.getObjValD TaxKernel.K.«net».name)).getInt?.toOption
    guard (taxable >= 0)
    return ((month, if treatment == "zero" then 0 else vat.standard), taxable)
  guard ((service && (treatment == "outside" || treatment == "exempt")) || (goods && treatment == "exempt"))
  guard (stated.all fun value => value.getInt?.toOption == some 0)
  return ((month, 0), 0)

private def domesticExemptSale (raw : Lean.Json) : Bool :=
  classifiedExemptGoods raw && raw.getObjValD TaxKernel.K.«export».name != .bool true

private def exemptSaleKnown (g : CanonGlobal) (raw : Lean.Json) : Bool :=
  exemptDateKnown g raw && domesticOrAbsent raw &&
    (raw.getObjVal? TaxKernel.K.«net».name).toOption.all (fun price => price.getNum?.toOption.any (fun number => number.mantissa >= 0)) &&
    (!(raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk || zeroAmount raw "consumptionTaxBase") &&
    raw.getObj?.toOption.any (fun fields => fields.toList.all (fun field =>
      ["good", "net", "date", "export", "consumptionTaxTreatment", "consumptionTaxBase"].contains field.1))

private def periodSaleCharge? (g : CanonGlobal) (sales : List Lean.Json) (hasGoodsOrUnknown : Bool) : Option Charge := do
  guard (sales.length == g.company.sales.length && noServiceCredit g)
  let (excluded, taxable) := sales.partition domesticExemptSale
  guard (excluded.all (exemptSaleKnown g))
  let stamped ← taxable.mapM (outboundBase? g)
  let due ← monthlyOutput? stamped 1
  let balance := supplyCharge g
  let provision := if hasGoodsOrUnknown then "; Tax Code arts. 248, 251(3), 254-255, 258, 264-266, 273: monthly output at the applicable rate, retaining the taxable value of confirmed zero-rated goods; no input credit or later customs refund assessed"
    else if sales.any exportedService then "; Tax Code arts. 246, 248, 252, 254-255, 258, 264(2),(6)-(7), 265-266, 273: monthly output on the established taxable service base, excluding exempt and outside supplies; goods export confirmation does not determine service VAT" else ""
  return charge .vat balance.tax (isum (stamped.map Prod.snd)) id (fun _ => due) (event := balance.event) (bearer := balance.bearer)
    (statute := balance.statute ++ provision ++ (if excluded.isEmpty then "" else "; Tax Code arts. 251(1), 264, 265-266, 268 and 273: exclude the exempt domestic supply from taxable turnover; separately account for ordinary taxable supplies and input VAT"))

private def vatResult (g : CanonGlobal) : List Charge × List String := Id.run do
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := (TaxKernel.K.«sales».arr company).toList
  if g.entity == .company && !sales.isEmpty && g.company.turnover >= 0 && g.company.turnover <= vat.threshold &&
      company.getObjValD TaxKernel.K.«consumptionTaxRegistered».name == .bool true && company.getObjValD TaxKernel.K.«vatRegistered».name == .bool false then
    return ([], ["5111 VAT total not computed: the supplier's registration declarations disagree; establish whether the certificate was effective for these supplies (Tax Code art. 245(3)-(6),(8))"])
  let hasGoodsOrUnknown := sales.any fun raw => goodsExport raw || unidentifiedExport raw
  let domesticExemption := sales.any domesticExemptSale
  if g.entity != .company || !(g.company.turnover > vat.threshold || (registered g && g.company.turnover >= 0)) || !(hasGoodsOrUnknown || sales.any exportedService || domesticExemption) then
    return domesticVatResult g
  let some due := periodSaleCharge? g sales hasGoodsOrUnknown | return ([], [if domesticExemption then
    "5111 VAT total not computed: establish the exempt domestic sale, the other dated taxable supplies and any eligible invoice credit for the period (Tax Code arts. 248, 251(1), 264-266, 268, 273)"
    else if hasGoodsOrUnknown then
    "5111 VAT total not computed: establish goods or service, applicable treatment, dated taxable value and invoice credit. Goods require product eligibility and customs confirmation; a later refund is separate (Tax Code arts. 248, 251, 254-255, 258, 264-266)"
    else "5111 VAT total not computed: establish the service place and treatment, dated taxable value, other supplies and eligible invoice credit; an exported service is not an export of goods (Tax Code arts. 246, 248, 252, 254-255, 258, 264-266, 273)"])
  let (basket, notes) := domesticVatResult { g with company := { g.company with sales := [], inputs := [] }, raw := g.raw.setObjVal! TaxKernel.K.«company».name (.mkObj []) }
  if !notes.isEmpty then return ([], notes)
  return (basket ++ [due], [])

def vatCoverage (g : CanonGlobal) : List String := (vatResult g).2

def families : List Family :=
  [{ name := "5111 VAT", covers := [.vat],
     run := fun _ g _ => (vatResult g).1 }]

def absent : List Absent := []
def notes : List String := ["TJ 5111: Tax Code as amended to 14.05.2025"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .cigarettes
      || s.good == .tobaccoOther || s.good == .petrol || s.good == .diesel || s.good == .communication) then
    ["excise (art. 285): rates are set by Government resolution, not read; telecom excise 7 % not modelled"] else [])
  ++ vatCoverage g

-- art. 397 (4): 14 % from 2024-01-01 to 2026-12-31
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 11400 } == 1400
#guard vat.embedded { good := .restaurants, amount := 10700 } == 700
#guard vat.net { turnover := 1000000, sales := [{ good := .other, net := 1000000 }] } == 0
#guard vat.net { turnover := 1000001, sales := [{ good := .other, net := 1000001 }] } == 140000

-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): art. 264(1)2) reduced rates "7 фоиз" and "5 фоиз"; art. 397 transitional standard rate 14 % for 2026
theorem anchor_vat_rates : vat.standard = 14 * 100 ∧ vat.reduced = 7 * 100 ∧ vat.reduced2 = 5 * 100 := by decide

end TjGlobal.Consumption
