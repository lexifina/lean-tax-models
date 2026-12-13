import XkGlobal.Model
import XkGlobal.CxxConcepts
import XkGlobal.Y2026.Model
import XkGlobal.HouseholdConcepts
import XkGlobal.Y2026.ChildAllowance
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import XkGlobal.FamilyIds

/-!
# XK: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

XK: `incomes[]` rent and taxable interest receipts enter the annual computation for their recipients under 05/L-028 arts. 3, 4, 7, 11, 13 and 48, excluding foreign-source receipts of an identified nonresident. Unattributed household aggregates retain the legacy convention.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace XkGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  []

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

private def rentByAdultKey : String := "xkRentByAdult"
private def interestByAdultKey : String := "xkInterestByAdult"

private def withinPITReceiptScope (g : CanonGlobal) (receipt : Income) : Bool :=
  if !receipt.foreign then true else
    let adult := (TaxKernel.K.«adults».arr g.household.raw)[receipt.person]?.getD .null
    match adult.getObjVal? TaxKernel.K.«taxResident».name with
    | .ok (.bool false) => false
    | _ => true

private def foldReceipts (g : CanonGlobal) (c : HouseholdLine) (raw : Json) (kind : IncomeKind) (key : String) : Json :=
  let receipts := g.incomes.filter fun receipt => receipt.kind == kind && withinPITReceiptScope g receipt
  let byAdult := if receipts.isEmpty then #[] else c.adults.zipIdx.toArray.map fun (_, owner) =>
    toJson (isum ((receipts.filter (·.person == owner)).map (·.amount)))
  if byAdult.isEmpty && (arrField raw key).isEmpty then raw else raw.setObjVal! key (.arr byAdult)

/-- 2 Dec 2026: Law 05/L-028 neni 14 par. 2 (Gazeta Zyrtare 22/2015): «Dhuratat në para apo gjësende të pranuara nga
rezidentët përfshihen në të ardhurat tjera, nëse dhuratat e tilla tejkalojnë shumën pesëmijë euro (5.000 €) në një
periudhë tatimore»; par. 3 exempts gifts between spouses, from a parent to a child and from children to parents. Gifts
received (`transfers` of kind gift) by each adult, when above 5 000 in the year. -/
private def giftsByAdult (g : CanonGlobal) (c : HouseholdLine) : Array Json :=
  let tot (owner : Nat) : Int := isum ((g.transfers.filter fun t => t.kind == .gift && t.person == owner && t.relation != .spouse && t.relation != .child && t.relation != .parent).map (·.statutoryValue))
  if c.adults.zipIdx.any (fun (_, o) => tot o > 5000) then c.adults.zipIdx.toArray.map fun (_, o) => toJson (if tot o > 5000 then tot o else 0) else #[]

def foldRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let r := foldReceipts g c (foldReceipts g c c.raw .rent rentByAdultKey) .interest interestByAdultKey
  let ga := giftsByAdult g c
  { c with raw := if ga.isEmpty then r else r.setObjVal! TaxKernel.K.«xkGiftsByAdult».name (.arr ga) }

private def receiptAt (amounts : Array Json) (owner : Nat) : Int :=
  match amounts[owner]? with
    | some (.num amount) => numToInt amount
    | _ => 0

private def residentForeignWorkWages (c : HouseholdLine) (owner : Nat) : Int :=
  let adult := (TaxKernel.K.«adults».arr c.raw)[owner]?.getD .null
  if CxxConcepts.optBool adult [TaxKernel.K.«taxResident».name] == some false then 0 else
    pos ((CxxConcepts.optInt adult [TaxKernel.K.«wagesForWorkAbroad».name]).getD 0)

private def postRetirementForeignWorkWages (c : HouseholdLine) (owner : Nat) : Int :=
  match c.adults[owner]? with
  | some adult => if XkTax.mayHavePreretirementWages adult.age then 0 else residentForeignWorkWages c owner
  | none => 0

private def pitWithReceipts (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  let rents := arrField c.raw rentByAdultKey
  let interest := arrField c.raw interestByAdultKey
  let gifts := TaxKernel.K.«xkGiftsByAdult».arr c.raw
  let foreignWages := fun (owner : Nat) => postRetirementForeignWorkWages c owner + receiptAt gifts owner
  if rents.isEmpty && interest.isEmpty && !c.adults.zipIdx.any (fun (_, owner) => foreignWages owner > 0) then
    m.pit args c
  else
    (XkTax.outWithReceipts c (receiptAt rents) (receiptAt interest) foreignWages).toJson

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family m]
    route := fun g => foldRecords g (m.route g)
    pit := pitWithReceipts m
    unsupported := fun args g => m.unsupported args g ++
      (if m.year == 2026 then XkGlobal.Social.healthInsuranceNotes g ++
        XkGlobal.Consumption.companyCreditNotes g ++ XkGlobal.Consumption.exciseBasketNotes g else []) ++
      (if !g.companyOnly && g.incomes.any (fun r => r.kind == .rent && r.amount != 0 && r.person >= g.household.adults.length)
       then ["1100: rent receipt with recipient outside the household not computed"] else []) ++
      (if !g.companyOnly && g.incomes.any (fun r => r.kind == .interest && r.amount != 0 && r.person >= g.household.adults.length)
       then ["1100: interest receipt with recipient outside the household not computed"] else []) ++
      (if !g.companyOnly && g.household.adults.zipIdx.any (fun (adult, owner) =>
        XkTax.mayHavePreretirementWages adult.age && residentForeignWorkWages g.household owner > 0)
       then ["1100: foreign employment income not computed where pension contributions may apply (Law 04/L-101 art. 6)"] else []) ++
      (if g.entity == .company && g.company.interestExpense > 0
       then ["1200: interest deduction eligibility and related-party market value not checked (Law 06/L-105 arts. 9, 10 and 15); provide disallowed amounts in company.addBacks"] else []) ++
      XkGlobal.Corporate.ordinaryDonationNotes g }

private def disposalAmount (sale : Json) (key : String) : Option Int :=
  match sale.getObjVal? key with
  | .ok (.num amount) => some (numToInt amount)
  | _ => none

private def homeWithBasis (g : CanonGlobal) : Bool :=
  let homes := g.disposals.zipIdx.filter fun (sale, _) => sale.kind == .home
  let rawSales := TaxKernel.K.«disposals».arr g.raw
  g.entity == .household && g.household.adults.length == 1 && !homes.isEmpty &&
    homes.all fun (sale, index) => sale.person == 0 &&
      (disposalAmount (rawSales[index]?.getD .null) "cost").isSome

private def recordedOwner (g : CanonGlobal) (sale : Disposal) (record : Json) : Bool :=
  sale.person < g.household.adults.length &&
    disposalAmount record "person" == some (Int.ofNat sale.person)

private def disposalMarketValue (record : Json) : Int :=
  (disposalAmount record "marketValueAtDisposal").getD 0

private def relatedValues (rules : List StackRule) (g : CanonGlobal) : CanonGlobal × Bool × List String :=
  let adultCount := g.household.adults.length
  if g.entity != .household || (adultCount != 1 && adultCount != 2) then (g, false, []) else
    let records := TaxKernel.K.«disposals».arr g.raw
    let assessed := g.disposals.zipIdx.map fun (sale, index) =>
      let record := records[index]?.getD .null
      if !(rules.any fun rule => rule.gainKinds.contains sale.kind) || (adultCount == 1 && sale.person != 0) ||
          !TaxKernel.K.«buyerConnected».bool record then (sale, false, none) else
        let observed := disposalMarketValue record
        if adultCount == 2 && !recordedOwner g sale record then
          (sale, false, some s!"1100: disposal {index + 1} ({sale.kind.name}): related-party valuation not computed; supply the individual seller (Law 05/L-028 arts. 31(1), 31(4))")
        else if observed <= 0 || (disposalAmount record "proceeds").isNone || (disposalAmount record "cost").isNone then
          (sale, false, some s!"1100: disposal {index + 1} ({sale.kind.name}): related-party valuation not computed; supply market value, sale consideration and basis (Law 05/L-028 art. 31(4))")
        else if sale.proceeds < observed then ({ sale with proceeds := observed }, true, none)
        else (sale, false, none)
    ({ g with disposals := assessed.map (·.1) }, assessed.any (·.2.1), assessed.filterMap (·.2.2))

private def positiveGainsWithOwners (rules : List StackRule) (g : CanonGlobal) : Bool :=
  if g.entity != .household || g.household.adults.length != 2 then false else
    let records := TaxKernel.K.«disposals».arr g.raw
    let sales := g.disposals.zipIdx.filter fun (sale, _) => rules.any fun rule => rule.gainKinds.contains sale.kind
    (sales.any fun (sale, _) => sale.gain > 0) && sales.all fun (sale, index) =>
      let record := records[index]?.getD .null
      recordedOwner g sale record && sale.gain >= 0 &&
        (disposalAmount record "cost").isSome && (disposalAmount record "proceeds").isSome &&
        (!TaxKernel.K.«buyerConnected».bool record || disposalMarketValue record > 0)

private def ordinaryGainWithReceipts (rules : List StackRule) (g : CanonGlobal) : Bool :=
  if g.entity != .household || g.household.adults.length != 1 then false else
    let receipts := g.incomes.filter fun receipt =>
      receipt.person == 0 && (receipt.kind == .rent || receipt.kind == .interest) && withinPITReceiptScope g receipt
    let records := TaxKernel.K.«disposals».arr g.raw
    let sales := g.disposals.zipIdx.filter fun (sale, _) => rules.any fun rule => rule.gainKinds.contains sale.kind
    (receipts.any (·.amount > 0) || postRetirementForeignWorkWages g.household 0 > 0) &&
      receipts.all (·.amount >= 0) &&
      (sales.any fun (sale, _) => sale.gain > 0) && sales.all fun (sale, index) =>
        let record := records[index]?.getD .null
        sale.person == 0 && sale.gain >= 0 && (disposalAmount record "cost").isSome &&
          (disposalAmount record "proceeds").isSome && !TaxKernel.K.«buyerConnected».bool record

private def withDisposals (m : GlobalModel) (rules : List StackRule) : GlobalModel :=
  let homeRules := rules.map fun rule =>
    if rule.gainKinds.contains .realEstate then
      { rule with gainKinds := .home :: rule.gainKinds,
                  statute := "Law 05/L-028 arts. 7(1.6), 31(1-5); MoF AI 01/2016 art. 33; art. 6 as replaced by Law 08/L-142 art. 5" }
    else rule
  let prepare := fun g =>
    let soleHome := homeWithBasis g
    let twoAdults := g.entity == .household && g.household.adults.length == 2
    let tryHome := twoAdults && g.disposals.any (·.kind == .home)
    let homeValues := if soleHome || tryHome then relatedValues homeRules g else (g, false, [])
    let home := soleHome || (tryHome && positiveGainsWithOwners homeRules homeValues.1)
    let admittedRules := if home then homeRules else rules
    let (valued, increased, notes) := if home then homeValues else relatedValues rules g
    let individual := positiveGainsWithOwners admittedRules valued
    let changed := increased && (!twoAdults || individual)
    let homeNotes := if tryHome && !home then homeValues.2.2.filter (fun note => !notes.contains note) else []
    let blocked := twoAdults && ((increased && !individual) || (tryHome && !home && homeValues.2.1))
    let notes := notes ++ homeNotes ++ (if blocked then
      ["1100: related-party valuation not applied; individual gain assessment requires identified owners, documented consideration and basis, and no remaining losses (Law 05/L-028 art. 31)"] else [])
    let pricedRules := if changed then admittedRules.map fun rule =>
      { rule with statute := rule.statute ++ "; Law 05/L-028 art. 31(4) and MoF AI 01/2016 art. 33(1): related-party market consideration" }
      else admittedRules
    let personalRules := if individual then pricedRules.map fun rule =>
      { rule with into := .selfEmployment,
                  statute := rule.statute ++ "; Law 05/L-028 arts. 3, 5 and 31(1): individual recipient" }
      else pricedRules
    let assessed := if changed then valued else g
    (assessed, personalRules, home || changed || individual || ordinaryGainWithReceipts rules assessed, notes)
  { m with
    families := m.families.map fun family =>
      if (family.id == some TaxKernel.Global.stackFamilyId) then
        { family with run := fun args g charges =>
            let (valued, pricedRules, changed, _) := prepare g
            if changed then stackCharges m.pit m.route pricedRules args valued else family.run args g charges }
      else family
    unsupported := fun args g =>
      let (valued, pricedRules, changed, valuationNotes) := prepare g
      let notes := m.unsupported args g ++ valuationNotes
      if !changed then notes else
        let oldKindNotes := XkGlobal.F3Stack0.kindNotes rules g
        let newKindNotes := XkGlobal.F3Stack0.kindNotes pricedRules valued
        let oldStackNotes := stackUnknown XkGlobal.base.pit XkGlobal.base.route rules args g
        (notes.filter fun note =>
          (!oldKindNotes.contains note || newKindNotes.contains note) && !oldStackNotes.contains note) ++
          stackUnknown m.pit m.route pricedRules args valued }

-- base: XkGlobal.dated
def before : DatedModel := XkGlobal.dated

private def withRoadVehicleScope (m : GlobalModel) : GlobalModel :=
  let is2026 := m.year == 2026
  let sourceTaxes := if is2026 then XkGlobal.F2Vehicles6.taxes26 else XkGlobal.F2Vehicles6.taxes25
  let sourceNotes := if is2026 then XkGlobal.F2Vehicles6.notes26 else XkGlobal.F2Vehicles6.notes25
  let label := "Taksa rrugore dhe ekologjike e automjeteve"
  let nonRoad : VehicleTax :=
    { name := label ++ " (outside scope)", kinds := [.boat, .aircraft],
      statute := "Law 04/L-117 art. 2(1.4): not a road motor vehicle" }
  let taxes := nonRoad :: (sourceTaxes.map fun tax => if tax.fixed > 0 then { tax with proRata := false } else tax)
  let roadFamily := { vehicleTaxFamily label taxes true with name := XkGlobal.F2Vehicles6.name }
  let assessed := if is2026 then (XkGlobal.Y2026.plan.familiesOf roadFamily).head?.getD roadFamily else roadFamily
  { m with
    families := m.families.map fun family =>
      if (family.id == some XkGlobal.FamilyIds.fam5200TaksaRrugoreDheEkologjikeEAutomje) then { family with run := assessed.run } else family
    unsupported := fun args g =>
      let oldVehicleNotes := sourceNotes g
      let notes := (m.unsupported args g).filter fun note =>
        note != "5200 Taxes on use of goods (motor vehicle taxes): not modelled (grade C: not read in the P7 pass)" &&
        !oldVehicleNotes.contains note
      notes ++ vehicleTaxUnknown label taxes g ++ vehicleTaxUnmatched label taxes g ++
        (if g.vehicles.any (fun vehicle => !nonRoad.kinds.contains vehicle.kind) then
          ["5200: assumes annual registration in Kosovo (Law 04/L-117 art. 5); foreign entry is not computed (art. 6)"]
         else []) }

def dated : DatedModel :=
  { before with
    base := withRoadVehicleScope (withDisposals (withMF before.base) XkGlobal.F3Stack0.rules25)
    years := before.years.map fun model =>
      if (toString model.year) == "2026" then
        (withRoadVehicleScope (withDisposals (withMF model) XkGlobal.F3Stack0.rules26)).withBenefits
          [XkGlobal.Y2026.ChildAllowance.rule]
      else withMF model }

end XkGlobal.MF
