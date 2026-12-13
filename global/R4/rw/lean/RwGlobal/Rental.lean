import TaxKernel.Global2
import RwTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RwGlobal.Rental
open TaxKernel TaxKernel.Global Lean

def statute := "Law 048/2023 arts. 5(c), 39–45 (Official Gazette Special, 14/09/2023)"

private def assignedSitus : List String :=
  "AD AE AF AG AI AL AM AO AQ AR AS AT AU AW AX AZ BA BB BD BE BF BG BH BI BJ BL BM BN BO BQ BR BS BT BV BW BY BZ CA CC CD CF CG CH CI CK CL CM CN CO CR CU CV CW CX CY CZ DE DJ DK DM DO DZ EC EE EG EH ER ES ET FI FJ FK FM FO FR GA GB GD GE GF GG GH GI GL GM GN GP GQ GR GS GT GU GW GY HK HM HN HR HT HU ID IE IL IM IN IO IQ IR IS IT JE JM JO JP KE KG KH KI KM KN KP KR KW KY KZ LA LB LC LI LK LR LS LT LU LV LY MA MC MD ME MF MG MH MK ML MM MN MO MP MQ MR MS MT MU MV MW MX MY MZ NA NC NE NF NG NI NL NO NP NR NU NZ OM PA PE PF PG PH PK PL PM PN PR PS PT PW PY QA RE RO RS RU RW SA SB SC SD SE SG SH SI SJ SK SL SM SN SO SR SS ST SV SX SY SZ TC TD TF TG TH TJ TK TL TM TN TO TR TT TV TW TZ UA UG UM US UY UZ VA VC VE VG VI VN VU WF WS YE YT ZA ZM ZW".splitOn " "

def fieldNat? (record : Json) (key : String) : Option Nat :=
  (record.getObjVal? key).toOption.bind fun value => value.getNat?.toOption

def present (record : Json) (key : String) : Bool := (record.getObjVal? key).isOk

structure Receipt where
  owner : Option Nat
  gross : Nat := 0
  interest : Nat := 0
  complete : Bool := false

def receipt? (g : CanonGlobal) (asset : Asset) (index : Nat) : Option Receipt := Id.run do
  let record := assetJson g index
  let interestKey := "documentedRentalBankInterestPaid"
  if !(present record "rent" || (jsonBool? record "let" == some true) || (lesseeOnRecord? record).isSome ||
       (fieldNat? record interestKey).getD 0 > 0) then return none
  if !asset.kind.isRealEstate && asset.kind != .other then return none
  let situs := (TaxKernel.K.«situs».str record).toUpper
  if situs != "RW" && assignedSitus.contains situs then return none
  let person := if present record "person" then fieldNat? record "person" else some asset.person
  let owner := person.filter (· < g.household.adults.length)
  let localPlace := situs == "RW"
  let rent := fieldNat? record "rent"
  let interest := if present record interestKey then fieldNat? record interestKey else some 0
  let letOK := !present record "let" || jsonBool? record "let" == some true
  if rent == some 0 && interest == some 0 && !(jsonBool? record "let" == some true) &&
      (lesseeOnRecord? record).isNone then return none
  return some {
    owner := owner
    gross := rent.getD 0
    interest := interest.getD 0
    complete := owner.isSome && asset.kind.isRealEstate && localPlace && rent.isSome && interest.isSome &&
      letOK && 2 * interest.getD 0 ≤ rent.getD 0 }

def receipts (g : CanonGlobal) : List Receipt :=
  let details := g.assets.zipIdx.filterMap fun (asset, index) => receipt? g asset index
  -- Law 048/2023 arts. 39, 42-43: the ordinary canonical gross-rent profile has one adult owner.
  if g.assets.isEmpty && g.incomes.isEmpty && RwTax.ordinaryRental g.household &&
      RwTax.ordinaryRental { g.household with raw := g.raw } && g.household.rentalIncome > 0 then
    [{ owner := some 0, gross := g.household.rentalIncome.toNat, complete := true }]
  else details

def otherRent (g : CanonGlobal) : Bool :=
  -- Law 048/2023 arts. 39, 42–43, OG Special 14/09/2023, both year keys:
  -- « bukode bw’umutungo utimukanwa uri mu Rwanda »; art. 43 uses « inyungu mbumbe ».
  -- Official copy: https://www.rra.gov.rw/fileadmin/user_upload/LAW_about_sources_of_revenues_for_decentralized_entities.pdf
  -- Held owners/RW/Law048_2023_RRA.pdf, SHA256 f231d166635543ff4d36d4d157fd19d0fc942ebe47793364b129c3e1eb51ad45.
  -- A matching positive gross aggregate summarizes the same complete property receipts.
  let items := receipts g
  let matched := g.household.rentalIncome > 0 && !items.isEmpty && items.all (·.complete) &&
    g.household.rentalIncome == Int.ofNat ((items.map (·.gross)).sum)
  (g.household.rentalIncome != 0 && !matched) ||
    g.incomes.any (fun item => item.kind == .rent && !item.foreign && item.amount != 0)

def rentalDue (baseTwice : Nat) : Nat := RwTax.rentalDue baseTwice

def charges (g : CanonGlobal) : List Charge := Id.run do
  if g.entity != .household || otherRent g then return []
  let items := receipts g
  if items.any (fun item => item.owner.isNone) then return []
  return g.household.adults.zipIdx.filterMap fun (_, owner) => Id.run do
    let group := items.filter (fun item => item.owner == some owner)
    if group.isEmpty || !group.all (·.complete) then return none
    let gross := (group.map (·.gross)).sum
    let baseTwice := gross - 2 * (group.map (·.interest)).sum
    return some (charge .pit "Rental income tax" gross (fun _ => (baseTwice / 2 : Nat))
      (fun _ => (rentalDue baseTwice : Nat)) (level := .local) (event := s!"adult {owner + 1}") (statute := statute))

def notes (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  (if otherRent g then ["Rental income tax: a rent aggregate or separate domestic income record does not identify the complete immovable-property receipts by owner and situs; no local assessment."] else []) ++
  (if (receipts g).any (!·.complete) then ["Rental income tax: incomplete owner, property classification, situs, actual annual rent or eligible bank interest; the affected owner's annual assessment is not computed."] else [])

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    -- Law 048/2023 arts. 39, 42-43: detailed receipts use the property assessment.
    -- Keep the original gross resources; only the payroll adapter skips the scalar rent in this case.
    route := fun g =>
      let c := model.route g
      if g.assets.isEmpty && g.incomes.isEmpty &&
          RwTax.ordinaryRental { c with raw := g.raw } then c else { c with rentalIncome := 0 }
    -- The local rental charge is booked by this family once, including the ordinary scalar profile.
    -- Preserve the existing zero legacy line.
    pitCharges := fun pj => (model.pitCharges pj).filter fun ch =>
      !ch.isId legacyLocalIncomeTaxId || ch.due == 0
    families := model.families ++ [{ name := "Local rental income tax", covers := [], run := fun _ g _ => charges g }]
    notes := model.notes ++ [RwTax.rentalScope]
    unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (model : DatedModel) : DatedModel := { model with base := wrap model.base, years := model.years.map wrap }

end RwGlobal.Rental
