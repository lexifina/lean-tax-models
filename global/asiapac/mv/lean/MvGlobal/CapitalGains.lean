import MvGlobal.Pit
import MvGlobal.ForeignDividends
import MvGlobal.Interest
import MvGlobal.PensionReceipts
import MvGlobal.Royalties
import MvGlobal.RentalReceipts
import MvGlobal.BusinessReceipts
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MvGlobal.CapitalGains
open TaxKernel TaxKernel.Global Lean

private def intakeKey := "_mvDisposalGains"
private def dividendKey := "_mvForeignDividends"
private def interestKey := "_mvOrdinaryInterest"
private def pensionKey := "_mvTaxablePensions"
private def royaltyKey := "_mvTaxableRoyalties"
private def rentKey := "_mvTaxableRent"
private def businessKey := "_mvTaxableBusinessReceipts"

private def has (record : Json) (field : String) : Bool := (record.getObjVal? field).isOk

private def optionalAmount (record : Json) (field : String) : Int :=
  if has record field then intField record field (-1) else 0

private def falseOrAbsent (record : Json) (field : String) : Bool :=
  !has record field || (record.getObjVal? field).toOption == some (.bool false)

private def absentOr (record : Json) (field value : String) : Bool :=
  !has record field || (record.getObjVal? field).toOption == some (.str value)

private def fullDate (record : Json) (field : String) : Option Nat := do
  let key ← dateKey? (strField record field)
  let year := key / 10000
  let month := key / 100 % 100
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let days := if month == 2 then (if leap then 29 else 28)
    else if [4, 6, 9, 11].contains month then 30 else 31
  if year != 0 && key % 100 <= days then some key else none

private def principalHome (year : Nat) (item : Disposal) (record : Json) : Except String Bool := do
  let scope := "principal-home exemption (s. 12 (ޒ))"
  let required := scope ++ " needs separate occupancy and ownership facts"
  match (record.getObjVal? TaxKernel.K.«mainHome».name).toOption with
  | some (.bool false) => return false
  | some (.bool true) =>
    if item.kind != .home || (record.getObjVal? TaxKernel.K.«wholeResidentialHome».name).toOption != some (.bool true) ||
        (record.getObjVal? TaxKernel.K.«soleOwner».name).toOption != some (.bool true) then throw required
    let some (.bool solePlace) := (record.getObjVal? TaxKernel.K.«soleOwnedPlace».name).toOption | throw required
    let some acquired := fullDate record "acquired" | throw required
    let some occupied := fullDate record "uninterruptedResidenceFrom" | throw required
    let some sold := fullDate record "date" | throw required
    if acquired / 10000 != item.acquiredYear || sold / 10000 != year || acquired > sold || occupied > sold then
      throw (scope ++ " has inconsistent acquisition, occupancy or disposal dates")
    if !solePlace then return false
    let first := max acquired occupied
    if first % 10000 == 229 then throw (scope ++ " does not compute a 29 February qualifying start")
    return sold >= first + 20000
  | _ => throw required

private structure Sale where
  person : Nat
  proceeds : Int
  exemptHome : Bool
  gain : Int
  kind : AssetKind
  date : Option Nat
  group : Option String

private def sale (g : CanonGlobal) (record : Json) : Except String Sale := do
  let item := parseDisposal record
  if !item.kind.isRealEstate then throw "the asset is not a home, building or land"
  if !absentOr record "disposedBy" "sale" || !absentOr record "acquiredBy" "purchase" ||
      !falseOrAbsent record "relatedParty" || !falseOrAbsent record "acquisitionRelatedParty" then
    throw "gift, inheritance, non-sale or related transactions require separate valuation"
  if TaxKernel.K.«assetUse».str record != "private" || !falseOrAbsent record "capitalAllowanceClaimed" then
    throw "private, non-income-producing use without a capital allowance is not established"
  let exemptHome ← principalHome g.year item record
  if !falseOrAbsent record "foreign" || !absentOr record "country" "MV" then
    throw "foreign asset or source is outside this computation"
  if item.acquiredYear == 0 || item.acquiredYear > g.year then
    throw "a valid acquisition year is required (Income Tax Regulation s. 93)"
  let proceeds := TaxKernel.K.«proceeds».int record (-1)
  let fees := optionalAmount record "costs"
  let improvements := optionalAmount record "improvementCosts"
  if proceeds <= 0 || fees < 0 || improvements < 0 || item.indexBp != 10000 then
    throw "positive cash proceeds and non-negative eligible unindexed costs are required"
  let cost ← if exemptHome then pure 0 else if item.acquiredYear < 2020 then do
    let marketValue := TaxKernel.K.«marketValue2020».int record (-1)
    if marketValue <= 0 then throw "the 1 January 2020 open market value is required (Income Tax Regulation s. 93)"
    if fees != 0 || improvements != 0 then
      throw "additional costs alongside the 1 January 2020 valuation are not computed"
    pure marketValue
  else do
    let acquisitionCost := TaxKernel.K.«cost».int record (-1)
    if acquisitionCost <= 0 then throw "positive acquisition cost is required"
    pure acquisitionCost
  if TaxKernel.K.«date».hasEntry record && !(TaxKernel.K.«date».str record).startsWith (toString g.year ++ "-") then
    throw "the disposal date is outside the selected tax year"
  let owner := if !TaxKernel.K.«person».hasEntry record && g.household.adults.length == 1 then 0 else TaxKernel.K.«person».int record (-1)
  if owner < 0 || owner.toNat >= g.household.adults.length then throw "identify the owner by adult index"
  let adult := (TaxKernel.K.«adults».arr g.household.raw)[owner.toNat]?.getD Json.null
  if !absentOr adult "residence" "MV" || !falseOrAbsent adult "nonResident" then
    throw "non-resident sellers are outside this computation"
  if optionalAmount adult "capitalLossCarryforward" != 0 then throw "brought-forward capital losses are not computed"
  let gain := if exemptHome then 0 else proceeds - cost - fees - improvements
  let date := fullDate record "date"
  let group : Option String ← match (record.getObjVal? TaxKernel.K.«sameClassDisposalGroup».name).toOption with
    | none => pure none
    | some (.str group) => do
      if group.isEmpty || !(date.any (fun day => day / 10000 == g.year)) then
        throw "a disposal group needs a nonempty identifier and valid sale date (s. 30 (ބ)(1))"
      pure (some group)
    | _ => throw "a disposal group identifier must be a string (s. 30 (ބ)(1))"
  pure { person := owner.toNat, proceeds, exemptHome, gain, kind := item.kind, date, group }

private def groupedGain (ordinary : List Sale) (adult : Json) : Except String Int := do
  let missing := "small disposals mixed with other proceeds need grouping and the period total (s. 30 (ބ)(1))"
  let groups ← ordinary.mapM fun item => do
    let some group := item.group | throw missing
    pure group
  let amounts : List (Int × Int) ← groups.eraseDups.mapM fun group => do
    let members := ordinary.filter (fun item => item.group == some group)
    let some first := members.head? | throw missing
    if !members.all (fun item => item.kind == first.kind && item.date == first.date) then
      throw "group members must share the property kind and disposal date (s. 30 (ބ)(1))"
    pure (sumInts (members.map (·.proceeds)), sumInts (members.map (·.gain)))
  let large := amounts.filter (fun amount => amount.1 > 40000)
  if large.length == amounts.length then return pos (sumInts (large.map Prod.snd))
  let period := sumInts (amounts.map Prod.fst)
  let .ok declared := (adult.getObjVal? TaxKernel.K.«privateDisposalPeriodProceeds».name).bind Json.getInt? | throw missing
  if declared != period then throw "the period total must match all listed private disposal proceeds (s. 30 (ބ)(1))"
  if period <= 100000 then return pos (sumInts (large.map Prod.snd))
  let small := amounts.filter (fun amount => amount.1 <= 40000)
  if sumInts (small.map Prod.fst) > 100000 then return pos (sumInts (amounts.map Prod.snd))
  throw missing

private def ownerGain (items : List Sale) (adult : Json) : Except String Int := do
  let ordinary := items.filter (fun item => !item.exemptHome)
  let grouped := ordinary.any (·.group.isSome)
  if !grouped && ordinary.all (·.proceeds > 40000) then return pos (sumInts (ordinary.map (·.gain)))
  if !grouped && !TaxKernel.K.«privateDisposalPeriodProceeds».hasEntry adult && sumInts (items.map (·.proceeds)) <= 40000 then return 0
  if ordinary.length != items.length then
    throw "small disposal grouping alongside an exempt principal home is not computed (s. 30 (ބ)(1))"
  groupedGain ordinary adult

private def afterCapitalLosses (year : Nat) (adult : Json) (netGain : Int) : Except String Int := do
  let some declared := (adult.getObjVal? TaxKernel.K.«capitalLossBalances».name).toOption | return netGain
  let .ok records := declared.getArr? | throw "dated unused capital losses must be listed (s. 34)"
  let balances : List (Nat × Int) ← records.toList.mapM fun record => do
    let some ending := fullDate record "periodEnded" | throw "a capital loss needs its accounting-period end (s. 34)"
    let origin := ending / 10000
    if ending % 10000 != 1231 || origin < 2020 || origin >= year then
      throw "only prior calendar-year periods under the Income Tax Act are computed for capital losses (s. 34)"
    let .ok amount := (record.getObjVal? TaxKernel.K.«unused».name).bind Json.getInt? |
      throw "the unused capital loss must be an integer amount (s. 34)"
    if amount < 0 then throw "the unused capital loss cannot be negative (s. 34)"
    pure (origin, amount)
  let origins := balances.map Prod.fst
  if origins.eraseDups.length != origins.length then throw "supply one capital loss balance per period (s. 34)"
  let eligible := balances.filter (fun balance => balance.1 + 5 >= year)
  let oldestFirst := eligible.mergeSort (fun older newer => older.1 <= newer.1)
  return oldestFirst.foldl (fun gain balance => pos (gain - balance.2)) netGain

private def gains (g : CanonGlobal) : Except String (Option (List Int)) := do
  if g.entity != .household || g.disposals.isEmpty then return none
  if g.household.capitalGains != 0 || optionalAmount g.household.raw "capitalLossCarryforward" != 0 then
    throw "aggregate gains or brought-forward losses cannot be combined with this disposal calculation"
  let records := (TaxKernel.K.«disposals».arr g.raw).toList
  if records.length != g.disposals.length then throw "the disposal records are missing"
  let items ← records.mapM (sale g)
  return some (← (List.range g.household.adults.length).mapM fun person => do
    let own := items.filter (·.person == person)
    if own.isEmpty then return 0
    let adult := (TaxKernel.K.«adults».arr g.household.raw)[person]?.getD Json.null
    let gain ← ownerGain own adult
    afterCapitalLosses g.year adult gain)

private def routed (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  match c.raw with
  | .obj fields =>
    let clean := (((((fields.erase intakeKey).erase dividendKey).erase interestKey).erase pensionKey).erase royaltyKey).erase rentKey
    let clean := clean.erase businessKey
    let stored := match gains g with
      | .ok (some amounts) => clean.insert intakeKey (toJson amounts)
      | _ => clean
    let stored := match (ForeignDividends.calculate g).1 with
      | some amounts => stored.insert dividendKey (toJson amounts)
      | none => stored
    let stored := match (Interest.calculate g).1 with
      | some amounts => stored.insert interestKey (toJson amounts)
      | none => stored
    let stored := match (PensionReceipts.calculate g).1 with
      | some amounts => stored.insert pensionKey (toJson amounts)
      | none => stored
    let stored := match (Royalties.calculate g).1 with
      | some amounts => stored.insert royaltyKey (toJson amounts)
      | none => stored
    let stored := match (RentalReceipts.calculate g).1 with
      | some amounts => stored.insert rentKey (toJson amounts)
      | none => stored
    let stored := match (BusinessReceipts.calculate g).1 with
      | some profits => stored.insert businessKey (toJson profits)
      | none => stored
    { c with raw := .obj stored }
  | _ => c

private def incomeAmounts (c : Canon) (field : String) : Option (List Int) :=
  ((c.raw.getObjVal? field).bind (fromJson? (α := List Int))).toOption

private def applyTo (m : GlobalModel) : GlobalModel :=
  { m with
    route := routed m,
    pit := fun args c =>
      let capital := incomeAmounts c intakeKey
      let dividends := incomeAmounts c dividendKey
      let interest := incomeAmounts c interestKey
      let pensions := incomeAmounts c pensionKey
      let royalties := incomeAmounts c royaltyKey
      let rent := incomeAmounts c rentKey
      let business := incomeAmounts c businessKey
      if [capital, dividends, interest, pensions, royalties, rent, business].any Option.isSome then
        (MvTax.computeWithReceiptIncome c capital dividends interest pensions royalties rent business).toJson
      else m.pit args c,
    unsupported := fun args g =>
      let gainNotes := match gains g with
        | .error reason => ["MV capital gains (Income Tax Act ss. 30–34): " ++ reason]
        | _ => []
      m.unsupported args g ++ gainNotes ++ (ForeignDividends.calculate g).2 ++ (Interest.calculate g).2 ++
        (PensionReceipts.calculate g).2 ++ (Royalties.calculate g).2 ++ (RentalReceipts.calculate g).2 ++
        (BusinessReceipts.calculate g).2 }

def dated (model : DatedModel) : DatedModel :=
  { base := applyTo model.base, years := model.years.map applyTo }

end MvGlobal.CapitalGains
