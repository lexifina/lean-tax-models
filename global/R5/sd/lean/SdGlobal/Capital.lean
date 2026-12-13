import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SdGlobal
open TaxKernel TaxKernel.Global Lean

def capitalStatute : String :=
  "Capital Gains Tax Act 1986 arts. 3, 5, 7–9 and Schedule II (2% of gain: تدفع الضريبة بنسبة 2% من الربح الناتج عن بيع الأصل الرأسمالي)"

def suppliedNonnegative (line : Json) (key : String) : Bool :=
  match line.getObjVal? key with
  | .ok (.num amount) => amount.mantissa >= 0
  | _ => false

def capitalLoss (global : CanonGlobal) : Option Int :=
  let household := global.raw.getObjValD TaxKernel.K.«household».name
  let amount := TaxKernel.K.«eligibleCapitalLossCarryforward».int household
  if amount == 0 then some 0 else
    match household.getObjVal? TaxKernel.K.«capitalLossYear».name with
    | .error _ => some amount
    | .ok rawYear =>
      match rawYear.getNat? with
      | .ok year =>
        if year == 0 || year >= global.year then none
        else if global.year - year <= 3 then some amount else some 0
      | .error _ => none

def capitalScope (global : CanonGlobal) : Bool :=
  let rawSales := TaxKernel.K.«disposals».arr global.raw
  let household := global.raw.getObjValD TaxKernel.K.«household».name
  global.entity == .household && global.household.adults.length == 1 &&
    global.household.adults.all (fun adult => adult.selfEmployment == 0) &&
    !global.disposals.isEmpty && rawSales.size == global.disposals.length &&
    global.household.capitalGains == 0 && global.transfers.isEmpty &&
    (match household.getObjVal? TaxKernel.K.«eligibleCapitalLossCarryforward».name with
     | .error _ => true
     | .ok _ => suppliedNonnegative household "eligibleCapitalLossCarryforward") &&
    global.disposals.all (fun sale => sale.kind == .vehicle) &&
    (global.disposals.all (fun sale => sale.gain >= 0) || global.disposals.all (fun sale => sale.gain <= 0)) &&
    rawSales.all (fun line =>
      (match line.getObjVal? TaxKernel.K.«person».name with
       | .error _ => true
       | .ok (.num index) => index.mantissa == 0
       | .ok _ => false) &&
      suppliedNonnegative line "proceeds" && TaxKernel.K.«proceeds».int line > 0 && suppliedNonnegative line "cost" &&
      (line.getObjVal? TaxKernel.K.«costs».name).isOk == suppliedNonnegative line "costs" &&
      (match line.getObjVal? TaxKernel.K.«sourceCountry».name with
       | .error _ => true
       | .ok (.str country) => country.toUpper == "SD"
       | .ok _ => false) &&
      ["foreign", "nonArmsLength", "relatedParty", "activeAsset"].all (fun key =>
        match line.getObjVal? key with | .error _ | .ok (.bool false) => true | .ok _ => false))

def capital : Family :=
  { name := "1100 Capital gains tax (vehicle sales)", covers := [.pit],
    run := fun _ global _ =>
      if capitalScope global then
        let amount := pos ((global.disposals.map Disposal.gain).foldl (· + ·) 0)
        let loss := (capitalLoss global).getD 0
        [charge .pit "Capital gains tax (private vehicle sales)" amount
          (fun gain => pos (gain - loss)) (fun taxable => taxable / 50) (statute := capitalStatute)]
      else [] }

def capitalDisposalUnsupported (global : CanonGlobal) : List String :=
  if global.entity == .household && global.household.capitalGains != 0 then
    ["1100 capital gains: the household aggregate is not assessed without asset-level details; the reported aggregate is not combined with detailed disposals"]
  else if global.disposals.isEmpty then []
  else if !capitalScope global then
    ["1100 capital gains: only ordinary domestic private vehicle sales of one individual with known proceeds and cost are modelled; other disposals, mixed gains and losses, or exceptional transfers are not modelled"]
  else if global.disposals.any (fun sale => sale.gain < 0) then
    ["1100 capital gains: carryforward of current-year vehicle losses to subsequent years is not modelled"]
  else if (capitalLoss global).isNone then
    ["1100 capital gains: no deduction for the dated loss without a valid year before the assessment year"]
  else []

def capitalUnsupported (global : CanonGlobal) : List String :=
  let transfers := TaxKernel.K.«transfers».arr global.raw
  capitalDisposalUnsupported global ++
    (if global.entity == .household && transfers.any (fun line => TaxKernel.K.«kind».str line == "gift") then
      ["1100 capital gains: any donor gain on a gift is outside this assessment (Capital Gains Tax Act 1986 arts. 6 and 12)"]
    else []) ++
    (if global.entity == .household && transfers.any (fun line => TaxKernel.K.«kind».str line == "inheritance") then
      ["1100 capital gains: any gain accrued or received before death is outside this assessment (Capital Gains Tax Act 1986 art. 13)"]
    else [])

-- provenance: statute (Capital Gains Tax Act 1986 Schedule II: «تدفع الضريبة بنسبة 2% من الربح الناتج عن بيع الأصل الرأسمالي»;
-- vehicle sold for 1,234,567, cost 234,560: gain 1,000,007; 2 % = 20,000.14, down 20,000)
#guard (match Json.parse "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":1234567,\"cost\":234560}]}" with
  | .ok j => (match parseGlobal j with | .ok g => (capital.run {} g []).map (·.due) == [20000] | .error _ => false)
  | .error _ => false)

end SdGlobal
