import PtGlobal.HouseholdConcepts
import PtGlobal.ActivePension
import PtGlobal.NonresidentIncome

/-!
# Professional receipts and accounting profit in IRS, 2025 and 2026

CIRS art. 31(1)(b): "0,75 aos rendimentos das atividades profissionais
especificamente previstas na tabela a que se refere o artigo 151.º".
The native selfEmployment input denotes gross professional receipts and its
personCalc already applies this coefficient. Pass the professional gross amount
through that input once. CIRS art. 28 supplies the existing regime selection.
Other services keep their gross receipts separate for the 0.35 coefficient
under CIRS art. 31(1)(c); no expense or contribution deduction is inferred.
Under art. 32, the already determined accounting profit enters separately.
Sources, versions, hashes and conditions

Independent services contributions use gross receipts, not the simplified
IRS base, under CRC arts. 162(1)(a) and 168(1).
-/
namespace PtGlobal.ProfessionalRevenue
open Lean TaxKernel TaxKernel.Global

def professional (a : Json) : Bool :=
  HouseholdConcepts.ptSimpl a && HouseholdConcepts.str a "businessActivity" == "profession"

def accounting (a : Json) : Bool :=
  !HouseholdConcepts.ptSimpl a && HouseholdConcepts.has a "businessCosts"

def simplifiedService (adult : Json) : Bool :=
  HouseholdConcepts.ptSimpl adult && HouseholdConcepts.str adult "businessActivity" != "goods"

def otherService (adult : Json) : Bool := simplifiedService adult && !professional adult

def finalServiceBase (adult : Json) : Int :=
  if NonresidentIncome.isNonresident adult &&
      HouseholdConcepts.str adult "businessSourceCountry" == "PT" &&
      ["services", "profession"].contains (HouseholdConcepts.str adult "businessActivity") &&
      (adult.getObjValAs? Bool "businessHasPermanentEstablishment").toOption == some false &&
      HouseholdConcepts.num adult "businessPayersRequiredToWithhold" > 1 &&
      !HouseholdConcepts.flag adult "businessTreatyRelief" then
    pos (HouseholdConcepts.num adult "businessRevenue")
  else 0

def active (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  (HouseholdConcepts.arr g.household.raw "adults").any fun adult =>
    (simplifiedService adult || accounting adult || finalServiceBase adult > 0) &&
      HouseholdConcepts.num adult "businessRevenue" > 0

def corrected (rs : List HouseholdConcepts.Rule) : List HouseholdConcepts.Rule :=
  rs.flatMap fun r => if r.key != "businessRevenue" then [r] else
    let simplifiedBase (a h : Json) : Int :=
      if accounting a || otherService a || finalServiceBase a > 0 then 0
      else if professional a then pos (HouseholdConcepts.num a "businessRevenue")
      else r.taxable a h
    let accountingBase (a h : Json) : Int := if accounting a && finalServiceBase a == 0 then r.taxable a h else 0
    let otherServiceBase (adult : Json) (_household : Json) : Int :=
      if otherService adult && finalServiceBase adult == 0 then pos (HouseholdConcepts.num adult "businessRevenue") else 0
    let simplifiedPart := { r with taxable := simplifiedBase }
    let accountingPart := { r with taxable := accountingBase, acts := [.add "pt_accountingProfit" .pit] }
    let otherServicePart := { r with taxable := otherServiceBase, acts := [.add "pt_otherServiceReceipts" .pit] }
    let finalPart := { r with
      statute := "CIRS arts. 18.º n.º 1 f), 71.º n.os 4 a), 5, 6 e 8, 101.º n.º 1",
      taxable := fun adult _ => finalServiceBase adult,
      acts := [.flat "IRS: retenção definitiva sobre serviços de não residente" 2500] }  -- CIRS art. 71.º n.os 4 a) e 8.
    [simplifiedPart, accountingPart, otherServicePart, finalPart]

def serviceContributionRules (rules : List HouseholdConcepts.Rule) : List HouseholdConcepts.Rule :=
  rules.map fun rule =>
    if rule.key != "businessRevenue" then rule else
      { rule with taxable := fun adult household =>
          if simplifiedService adult then pos (HouseholdConcepts.num adult "businessRevenue") -- CRC art. 162(1)(a).
          else rule.taxable adult household }

def carAgeFactor (age : Nat) : Int :=
  ([10000, 8000, 6500, 5500, 4500, 3500, 3000, 2500, 2000, 1500] : List Int).getD age 1000  -- Portaria n.º 383/2003, tabela anexa.

def carValue (adult : Json) (social : Bool) : Int :=
  let listPrice := pos (HouseholdConcepts.num adult "companyCarListPrice")
  let cost := ((adult.getObjValAs? Int "companyCarAcquisitionCost").toOption.map pos).getD listPrice
  let months := min 12 (pos ((adult.getObjValAs? Int "companyCarMonthsUsed").toOption.getD 12))
  let written := (adult.getObjValAs? Bool "companyCarWrittenPrivateUse").toOption
  let permanent := (adult.getObjValAs? Bool "companyCarPermanentAssignment").toOption
  let expenses := (adult.getObjValAs? Bool "companyCarEmployerPaysExpenses").toOption.getD true
  if !written.getD true then 0
  else if social then
    let restUse := written == some true && permanent == some true &&
      TaxKernel.boolField adult "companyCarWeeklyRestUse"  -- CRC art. 46.º-A n.º 2: “expressa possibilidade de utilização nos dias de descanso semanal”.
    let excluded := pos (HouseholdConcepts.num adult "companyCarRestOvertimeExcludedMonths")  -- CRC art. 46.º-A n.º 3: months meeting either overtime threshold.
    let eligibleMonths := if restUse then pos (months - excluded) else if permanent.getD true && expenses then months else 0
    HouseholdConcepts.bp cost (75 * eligibleMonths)  -- CRC art. 46.º-A n.º 4: “0,75% do custo de aquisição”.
  else
    match (adult.getObjValAs? Nat "companyCarAgeOnJanuary1").toOption with
    | some age => cost * carAgeFactor age * 75 * months / 100000000  -- CIRS art. 24.º n.os 5 e 7.
    | none => HouseholdConcepts.bp
        (((adult.getObjValAs? Int "companyCarMarketValueOnJanuary1").toOption.map pos).getD listPrice) (75 * months)

def carRules (rules : List HouseholdConcepts.Rule) (social : Bool) : List HouseholdConcepts.Rule :=
  rules.flatMap fun rule => if rule.key != "companyCarListPrice" then [rule] else
    let revised := { rule with
      name := if social then "Contribuições: viatura atribuída ao trabalhador" else rule.name,
      statute := if social then "CRC art. 46.º n.º 2 s) e art. 46.º-A n.os 1 a 4: 0,75 % do custo de aquisição"
        else "CIRS art. 2.º n.º 3 b) 9), art. 24.º n.os 5 e 7 e Portaria n.º 383/2003: 0,75 % do valor de mercado a 1 de janeiro por mês",
      taxable := fun adult _ => carValue adult social }
    let variants (key : String) : List HouseholdConcepts.Rule :=
      let useKey (adult : Json) := key == rule.key || !HouseholdConcepts.has adult rule.key
      let ordinaryBase (adult _household : Json) : Int :=
        if useKey adult && (ActivePension.rates adult).isNone then carValue adult social else 0
      let pensionBase (adult _household : Json) : Int :=
        if useKey adult && (ActivePension.rates adult).isSome then carValue adult false else 0
      let ordinary := { revised with key, taxable := ordinaryBase }
      let pensionPit := { revised with key, acts := [.add "pt_taxableCarBenefit" .pit], taxable := pensionBase }
      if social then [ordinary] else [ordinary, pensionPit]
    variants rule.key ++ variants "companyCarAcquisitionCost"

def family (m : GlobalModel) (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) : Family :=
  let original := HouseholdConcepts.family m rs ds
  let revised := HouseholdConcepts.family m (carRules (corrected rs) false) ds
  let workerContributions := HouseholdConcepts.family m (carRules (serviceContributionRules rs) true) ds
  { original with run := fun args g previous =>
      let before := original.run args g previous
      let supportedYear := g.year == 2025 || g.year == 2026
      let adults := HouseholdConcepts.arr g.household.raw "adults"
      let carActive := supportedYear && adults.any fun adult =>
        HouseholdConcepts.has adult "companyCarListPrice" || HouseholdConcepts.has adult "companyCarAcquisitionCost"
      let pitActive := active g || carActive
      let contributionActive := carActive || (supportedYear && adults.any fun adult =>
        simplifiedService adult && HouseholdConcepts.num adult "businessRevenue" > 0)
      let revisedContribution (c : Charge) : Bool :=
        (carActive && HouseholdConcepts.Heads.ssc.sel c) || (contributionActive && c.oecd == .sscEmployee)
      before.filter (fun charge => (!pitActive || charge.oecd != .pit) &&
        !revisedContribution charge) ++
        (if pitActive then (revised.run args g previous).filter (fun charge => charge.oecd == .pit) else []) ++
        (if contributionActive then
          (workerContributions.run args g previous).filter revisedContribution else []) }

def wrap (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m rs ds] }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 d.base,
    years := d.years.map fun m =>
      if m.year.toNat?.getD 2026 >= 2026 then wrap HouseholdConcepts.rules26 HouseholdConcepts.disp26 m
      else wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 m }

end PtGlobal.ProfessionalRevenue
