import PtGlobal.HouseholdConcepts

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
  if (adult.getObjValAs? Bool "resident").toOption == some false &&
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

def family (m : GlobalModel) (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) : Family :=
  let original := HouseholdConcepts.family m rs ds
  let revised := HouseholdConcepts.family m (corrected rs) ds
  let workerContributions := HouseholdConcepts.family m (serviceContributionRules rs) ds
  { original with run := fun args g previous =>
      let before := original.run args g previous
      let pitActive := active g
      let contributionActive := (g.year == 2025 || g.year == 2026) &&
        (HouseholdConcepts.arr g.household.raw "adults").any fun adult =>
          simplifiedService adult && HouseholdConcepts.num adult "businessRevenue" > 0
      before.filter (fun charge => (!pitActive || charge.oecd != .pit) &&
        (!contributionActive || charge.oecd != .sscEmployee)) ++
        (if pitActive then (revised.run args g previous).filter (fun charge => charge.oecd == .pit) else []) ++
        (if contributionActive then
          (workerContributions.run args g previous).filter (fun charge => charge.oecd == .sscEmployee) else []) }

def wrap (rs : List HouseholdConcepts.Rule) (ds : List HouseholdConcepts.DispRule) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m rs ds] }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 d.base,
    years := d.years.map fun m =>
      if m.year.toNat?.getD 2026 >= 2026 then wrap HouseholdConcepts.rules26 HouseholdConcepts.disp26 m
      else wrap HouseholdConcepts.rules25 HouseholdConcepts.disp25 m }

end PtGlobal.ProfessionalRevenue
