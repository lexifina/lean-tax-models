import TdGlobal.Model
import TdGlobal.DrinkDuty
import TdGlobal.OutboundDividend
import TdGlobal.Housing
import TdGlobal.Publications
import TdGlobal.MedicalGoods
import TdGlobal.WovenCotton
import TdGlobal.RetailRegime
import TdGlobal.ExportScope
import TdGlobal.VatSettlement
import TdGlobal.AlcoholEntry
import TdGlobal.WageItems
import TdGlobal.PublicInterest
import TdGlobal.PrivatePropertySale
import TdGlobal.TrainingCredit
import TdGlobal.IndividualRetail
import TdGlobal.PrivateRent
import TdGlobal.MilkDuty
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TdGlobal.FamilyIds

/-! # TD: 2026 year key
CGI art. 1 V: « 15% au revenu net de chaque catégorie excepté l’IRPP/loyer de 10% » (LF 2026 art. 3).
The annual personal capital calculation covers ordinary net interest, dividends and resident property rent before withholding.
-/
namespace TdGlobal.Y2026
open TaxKernel TaxKernel.Global
private def isService (good : Good) : Bool := good == .hotels || good == .restaurants

private def careOrTuition (good : Good) : Bool := good == .health || good == .education

private def exemptInvoice (good : Good) : Bool := good == .newspapers || good == .rent || careOrTuition good

private def careLines (g : CanonGlobal) : Bool :=
  g.consumption.any (careOrTuition ·.good) || (g.entity == .company &&
    (g.company.sales.any (careOrTuition ·.good) || g.company.inputs.any (careOrTuition ·.good)))

private def careFee (year : Nat) (good : Good) (row : Lean.Json) (importDefault : Bool) : Option Good := do
  let _ ← EventYear.ofRow year row
  let absentOrFalse := fun key => match row.getObjVal? key with
    | .error _ => true
    | .ok value => value == .bool false
  guard (!importDefault && absentOrFalse "imported" && absentOrFalse "export")
  guard (!(row.getObjVal? TaxKernel.K.«serviceCountry».name).isOk || (TaxKernel.K.«serviceCountry».str row).toUpper == "TD")
  let service := TaxKernel.K.«serviceKind».str row
  let provider := TaxKernel.K.«providerKind».str row
  if good == .education then
    guard (service == "tuition" && provider == "educationalEstablishment" &&
      (row.getObjVal? TaxKernel.K.«nationalEducationMinistryApproval».name).toOption == some (.bool true) &&
      (row.getObjVal? TaxKernel.K.«approvedTuitionPrice».name).toOption == some (.bool true))
  else
    let clinical := ["medicalExamination", "consultation", "medicalCare", "medicalBiologyAnalysis"].contains service
    guard ((provider == "healthFacility" && (clinical || ["hospitalisation", "prosthesisSupply"].contains service)) ||
      (["medicalProfessional", "paramedicalProfessional"].contains provider && clinical &&
        (row.getObjVal? TaxKernel.K.«withinLicensedPractice».name).toOption == some (.bool true)))
  return good

private def leaseLines (g : CanonGlobal) : Bool :=
  g.consumption.any (·.good == .rent) || (g.entity == .company &&
    (g.company.sales.any (·.good == .rent) || g.company.inputs.any (·.good == .rent)))

private def bareLease (year : Nat) (row : Lean.Json) (importDefault : Bool) : Option Good := do
  let _ ← EventYear.ofRow year row
  let localBool := fun key expected => match row.getObjVal? key with
    | .error _ => true
    | .ok value => value == .bool expected
  guard (!importDefault && localBool "imported" false && localBool "export" false)
  if (row.getObjVal? TaxKernel.K.«propertyCountry».name).isOk then
    guard ((TaxKernel.K.«propertyCountry».str row).toUpper == "TD")
  guard ((row.getObjVal? TaxKernel.K.«lessorRealEstateProfessional».name).toOption == some (.bool false))
  guard (["barePremises", "bareResidentialBuilding", "undevelopedLand"].contains (TaxKernel.K.«leaseKind».str row))
  guard (localBool "furnished" false && localBool "serviced" false && localBool "financeLease" false)
  return .rent

private def publicationLines (g : CanonGlobal) : Bool :=
  let has := fun (rows : Array Lean.Json) => rows.any fun row => Publications.relevant (Good.ofString (TaxKernel.K.«good».str row)) row
  let co := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  has (TaxKernel.K.«consumption».arr g.raw) || (g.entity == .company && (has (TaxKernel.K.«sales».arr co) || has (TaxKernel.K.«inputs».arr co)))

private def carriageLines (g : CanonGlobal) : Bool :=
  g.consumption.any (·.good == .transport) || (g.entity == .company &&
    (g.company.sales.any (·.good == .transport) || g.company.inputs.any (·.good == .transport)))

private def medicalGoodsLines (g : CanonGlobal) : Bool :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  (TaxKernel.K.«consumption».arr g.raw).any MedicalGoods.relevant || (g.entity == .company &&
    ((TaxKernel.K.«sales».arr company).any MedicalGoods.relevant || (TaxKernel.K.«inputs».arr company).any MedicalGoods.relevant))

private def relevant (g : CanonGlobal) : Bool :=
  WovenCotton.lines g || medicalGoodsLines g || careLines g || leaseLines g || carriageLines g || publicationLines g || g.consumption.any (isService ·.good) || (g.entity == .company &&
    (g.company.sales.any (isService ·.good) || g.company.inputs.any (isService ·.good)))

private def invoiceGood (year : Nat) (good : Good) (row : Lean.Json) (importDefault := false) (realByTurnover := false) : Option Good := do
  if WovenCotton.relevant row then return ← WovenCotton.classify year good row importDefault false
  if MedicalGoods.relevant row then return ← MedicalGoods.classify year good row
  if careOrTuition good then return ← careFee year good row importDefault
  if good == .rent then return ← bareLease year row importDefault
  if Publications.relevant good row then return ← Publications.classify year good row importDefault
  if good == .transport then return ← InvoiceScope.carriage year row importDefault
  if good == .clothing then return .other
  if !isService good then return good
  if TaxKernel.K.«imported».bool row importDefault then none else
    let serviceYear ← EventYear.ofRow year row
    if serviceYear == 2026 then return good
    if serviceYear != 2025 then none else
      let key := if good == .hotels then "tdApprovedTouristAccommodation" else "tdSupplierRealRegime"
      match row.getObjVal? key with
      | .ok (.bool true) => some good
      | .ok (.bool false) => if good == .hotels then some .other else none
      | .error _ => if good == .restaurants && realByTurnover then some good else none
      | _ => none

-- provenance: statute (LF 2026 art. 30, CGI art. 229 I (ancien and nouveau): réel from 500 millions of FCFA hors TVA)
def realTurnoverMin : Nat := 500000000

private def invoiceView (year : Nat) (g : CanonGlobal) : CanonGlobal × List String := Id.run do
  let eventYear := ((lineDate? g).bind dateYear?).getD year
  let rawBasket := TaxKernel.K.«consumption».arr g.raw
  let imported := strList g.raw "importedGoods"
  let basket := g.consumption.zipIdx.filterMap fun (spend, index) => do
    let good ← invoiceGood eventYear spend.good (rawBasket[index]?.getD .null) (imported.contains spend.good.name)
    return { spend with good }
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  let rawSales := TaxKernel.K.«sales».arr company
  let sourceYear := TaxKernel.K.«year».nat g.raw (natField ((g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD .null) "year" g.year)
  let realByTurnover := sourceYear == 2025 && ((company.getObjVal? TaxKernel.K.«turnover».name).toOption.bind (·.getNat?.toOption)).any (· ≥ realTurnoverMin)
  let sales := g.company.sales.zipIdx.filterMap fun (sale, index) => do
    if sale.exported && WovenCotton.relevant (rawSales[index]?.getD .null) then
      let _ ← WovenCotton.classify eventYear sale.good (rawSales[index]?.getD .null) false true
      return sale
    if sale.exported && MedicalGoods.relevant (rawSales[index]?.getD .null) then none else
    if sale.exported && (sale.good == .rent || careOrTuition sale.good) then none else
    if sale.exported && sale.good == .transport then
      let row := rawSales[index]?.getD .null
      if (TaxKernel.K.«routeCountries».arr row).any (fun state => state.getStr?.toOption.any (fun code => OutboundDividend.foreignState code.toUpper)) && InvoiceScope.carriage eventYear row == some .transport then return sale else none
    if sale.exported then return sale
    let good ← invoiceGood eventYear sale.good (rawSales[index]?.getD .null) (realByTurnover := realByTurnover)
    return { sale with good }
  let missingSale := g.entity == .company && sales.length != g.company.sales.length
  let rawInputs := TaxKernel.K.«inputs».arr company
  let inputs := g.company.inputs.zipIdx.filterMap fun (item, index) => do
    let row := rawInputs[index]?.getD .null
    if item.net != 0 && (WovenCotton.relevant row || item.good == .clothing) then
      let good ← invoiceGood eventYear item.good row
      return { item with good }
    if item.net != 0 && MedicalGoods.relevant row then
      let good ← MedicalGoods.classify eventYear item.good row
      return { item with good }
    if item.net != 0 && careOrTuition item.good then
      let _ ← careFee eventYear item.good row false
      return item
    if item.net != 0 && item.good == .rent then
      let _ ← bareLease eventYear row false
      return item
    if item.net != 0 && item.good == .transport then
      let good ← invoiceGood eventYear item.good row
      if good != .transport then none else return item
    if item.net == 0 || !Publications.relevant item.good row then return item
    let good ← Publications.classify eventYear item.good row
    if good != .newspapers then none else return { item with good }
  let uncertainCredit := g.entity == .company && (inputs.length != g.company.inputs.length ||
    ((sales.any (fun sale => exemptInvoice sale.good && sale.net != 0) || g.company.sales.zipIdx.any (fun (sale, index) => sale.net != 0 && (sale.good == .transport || (sale.exported && Publications.relevant sale.good (rawSales[index]?.getD .null))))) && inputs.any (fun item => item.net != 0 && !exemptInvoice item.good && item.good != .transport)))
  let press := publicationLines g
  let travel := carriageLines g
  let unknownCredit := g.entity == .company && g.company.inputs.any (fun input => input.net != 0 && isService input.good)
  let notes := (if basket.length != g.consumption.length then
      [if travel then "CGI art. 238: unclassified service or publication omitted. Only identified carriage, itinerary and transaction years are priced." else if press then "CGI arts. 230/238: unclassified publication or service omitted. Basket VAT covers priced lines only." else "CGI art. 238: hospitality basket line omitted; domestic service, date or 2025 supplier status not established. Basket VAT covers priced lines only."] else []) ++
    (if missingSale then [if press || travel then "CGI arts. 230/238: business net VAT not computed; output tax is undetermined for a sale." else "CGI art. 238: business net VAT not computed; domestic hospitality output tax is undetermined for a sale."] else []) ++
    (if unknownCredit then ["CGI arts. 239–246: business net VAT not computed; hospitality purchase credit eligibility is not established."] else []) ++
    (if uncertainCredit then [if travel then "CGI arts. 238–246: net business VAT not computed; transport input tax or allocation and deduction entitlement not established." else "CGI arts. 230, 239–246: net business VAT not computed; publication classification or allowable input tax on exempt activities not established."] else [])
  let pricingNotes := if WovenCotton.lines g then
    (if basket.length != g.consumption.length then ["CGI arts. 230/238: unclassified basket lines omitted. For woven cotton fabric distinguish a domestic sale, local origin in 2025 and any separate customs transaction."] else []) ++
    (if missingSale || unknownCredit || uncertainCredit then ["CGI arts. 230, 238–246: net business VAT not computed; supply, territory, input tax or allocation to taxable activity undetermined."] else [])
    else if medicalGoodsLines g then
    (if basket.length != g.consumption.length then ["CGI art. 230, 15°: unclassified basket lines omitted; the medical goods exemption requires a listed tariff and consistent goods and transaction facts."] else []) ++
    (if missingSale || unknownCredit || uncertainCredit then ["CGI arts. 230, 239–246: net business VAT not computed; a supply or input is unclassified, or input allocation to exempt sales is undetermined."] else [])
    else if careLines g then
    (if basket.length != g.consumption.length then ["CGI art. 230: unclassified basket lines omitted. Separate clinical fees, tuition, meals and accommodation; identify the provider and relevant approvals."] else []) ++
    (if missingSale || unknownCredit || uncertainCredit then ["CGI arts. 230, 239–246: business net VAT not computed; classification of sales or input tax attributable to taxable activities is undetermined."] else [])
    else if !leaseLines g then notes else
    (if basket.length != g.consumption.length then ["CGI arts. 227/230/238: unclassified supplies omitted from basket; rent requires the type of letting, situs and lessor status."] else []) ++
    (if missingSale || unknownCredit || uncertainCredit then ["CGI arts. 227/230/238–246: business net VAT not computed; sale classification, input tax or allocation to exempt activity not established."] else [])
  return ({ g with consumption := basket, company := { g.company with inputs, sales := if missingSale || unknownCredit || uncertainCredit then [] else sales } }, pricingNotes)

-- provenance: statute (LF 2026 art. 32, CGI art. 238 (nouveau): 9 % on hotel and restaurant services; art. 73: centimes additionnels 10 % of the principal; 9 × 1,10 = 9,9 % = 990 bp)
def serviceReducedBp : Int := 9 * 110

private def serviceVat (year : Nat) : Family :=
  let rates : Vat := { TdGlobal.vatX with
    reduced := serviceReducedBp
    classOf := fun good => if good == .transport then .zero else if exemptInvoice good then .exempt else if isService good || good == .clothing then .reduced else TdGlobal.vatX.classOf good }
  let priced := TdGlobal.invoiceVat rates "CGI arts. 229 I et 238 I, 1°–2° (LF 2026 arts. 30, 32, ancien/nouveau); centimes provinciaux et communaux, LF 2026 art. 73: 9 % et centimes, soit 9,9 %, pour les prestations visées; taux normal facturé 19,25 %."
  { TdGlobal.vat with
    run := fun args g previous =>
      if WovenCotton.lines g then
        (TdGlobal.invoiceVat rates "CGI arts. 230, 238 I et 239–246; LF 2026 arts. 32, 73 : tissu de coton identifié, 9 % et centimes soit 9,9 % pour la vente intérieure (produit local en 2025) ; autres opérations classées séparément.").run args (invoiceView year g).1 previous
      else if medicalGoodsLines g then
        (TdGlobal.invoiceVat rates "CGI art. 230, 15° (LF 2026 art. 31, ancien et nouveau) : produits médicaux du tableau exonérés, sans crédit de TVA facturée sur ces biens ; autres opérations classées séparément (CGI arts. 238–246).").run args (invoiceView year g).1 previous
      else if careLines g then
        (TdGlobal.invoiceVat rates "CGI art. 230, 10°, 11° et 21° (LF 2026 art. 31): soins et enseignement dans les conditions prévues; autres fournitures classées séparément.").run args (invoiceView year g).1 previous
      else if leaseLines g then
        (TdGlobal.invoiceVat rates "CGI arts. 227, 230, 9° et 23°, 238 (LF 2026 arts. 29, 31, 32): locations de terrains non aménagés et de locaux nus; autres opérations classées séparément.").run args (invoiceView year g).1 previous
      else if carriageLines g then
        (TdGlobal.invoiceVat rates "CGI arts. 227, 230, 238 I, 3° (LF 2026 arts. 29, 31, 32): transports internationaux (ancien), transports aériens (nouveau), taux zéro ou taux normal et centimes selon la prestation.").run args (invoiceView year g).1 previous
      else if publicationLines g then
        (TdGlobal.invoiceVat rates "CGI art. 230, 4° et 15° (LF 2026 art. 31, ancien/nouveau): journaux et périodiques, hors recettes de publicité; imprimés scolaires selon désignation tarifaire. CGI art. 238 et centimes (LF art. 73) pour les opérations taxables.").run args (invoiceView year g).1 previous
      else if relevant g then priced.run args (invoiceView year g).1 previous else TdGlobal.vat.run args g previous }

private def withServices (year : Nat) : GlobalModel :=
  let invoice := serviceVat year
  let retail : Family := { invoice with run := fun args g previous => invoice.run args (RetailRegime.view year g).1 previous }
  { TdGlobal.model with
    families := TdGlobal.model.families.map fun family =>
      if (family.id == some TdGlobal.FamilyIds.fam5111TaxeSurLaValeurAjouteeCentimesAdd) then VatSettlement.family retail else family
    unsupported := fun args g =>
      let (priced, sellerNotes) := RetailRegime.view year g
      let notes := (TdGlobal.model.unsupported args g).filter (fun note => !(priced.consumption.isEmpty && !sellerNotes.isEmpty && note.startsWith "CGI art. 238: the basket assumes"))
      let notes := notes ++ sellerNotes ++ VatSettlement.notes retail args g
      let g := priced
      let g := VatSettlement.view g
      if !relevant g then notes else
        (notes.map fun note => if note.startsWith "CGI art. 238: the basket assumes" then
          if WovenCotton.lines g then "CGI art. 238 I: woven cotton fabric is distinguished from unspecified clothing. Customs entries are separate from domestic taxable sales." else
          if medicalGoodsLines g then "CGI art. 230, 15°: the identified listed medical goods are exempt, not zero-rated exports. Other priced basket lines retain their own VAT treatment." else
          if careLines g then "CGI art. 230, 10°, 11° and 21°: identified domestic medical services and qualifying tuition are exempt; remaining priced lines retain their own rate." else
          if leaseLines g then "CGI arts. 227, 230, 238: domestic bare leases by non-professional property lessors distinguished; rates for other priced goods are unchanged." else
          (if carriageLines g then "CGI art. 238: ordinary carrier fares distinguished by route, mode and transaction year; separate public levies and fees are not fares." else if publicationLines g then "CGI arts. 230/238: publication sales are distinguished from advertising; unidentified supplies are not certified exempt." else "CGI art. 238: the basket assumes domestic taxable supplies; hospitality service lines are distinguished. Other product, origin and exemption conditions are not determined.") else note) ++ (invoiceView year g).2 }

def baseline : GlobalModel := MilkDuty.attach (NewEnterprise.attach 2025 (Housing.attach 2025 (OutboundDividend.attach (DrinkDuty.attach (withServices 2025))))) |> ExportScope.attach |> AlcoholEntry.attach |> WageItems.attach |> PublicInterest.attach 2025 |> PrivatePropertySale.attach 2025 |> IndividualRetail.attach 2025 |> PrivateRent.attach 2025
/-- LAW_FIX (reviewer A25 2026-12-12): Loi n° 008/AN/SENAT/2025 portant loi de finances 2026 (scan, OCR in
`law/td_lf2026_loi008-an-senat-2025_20261127_ocr_eng.txt`), "Pour compter du 1er janvier 2026": art. 10, CGI art. 82
(nouveau) "retenue à la source au taux 15%" (ancien 18%); art. 11, CGI art. 84 (nouveau) "prélèvement libératoire de
15%"; art. 12, CGI art. 90 (nouveau) "retenue à la source au taux de 15%"; art. 14, CGI art. 118 (nouveau) "au taux de
15%". The 2026 key carried the 2025 rate of 18 % forward for these three families. -/
def ircm26 : Family :=
  R4.finalWhtFamily .dividend "Retenue IRCM (revenus distribués)" 1500 "CGI art. 82 (nouveau), LF 2026 art. 10 (15 %)"
def intWht26 : Family := Family.withFamilyId (
  R4.finalWhtFamily .interest "Retenue sur revenus des créances" 1500 "CGI arts. 84 et 118 (nouveaux), LF 2026 arts. 11 et 14 (15 %)") ⟨"TdGlobal.intWht"⟩
def pv26 : Family := Family.withFamilyId (
  R4.gainsFamily "Retenue sur les plus-values" 1500 [.listedShares, .unlistedShares, .realEstate, .land, .home] "CGI art. 90 (nouveau), LF 2026 art. 12 (15 %)") ⟨"TdGlobal.pv"⟩
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
#guard ((ircm26.run [] TdGlobal.ircmT []).map (·.due)) == [150000]
#guard ((intWht26.run [] TdGlobal.intWhtT []).map (·.due)) == [150000]
#guard ((pv26.run [] TdGlobal.pvT []).map (·.due)) == [300000]
#guard ircm26.name == TdGlobal.ircm.name && intWht26.name == TdGlobal.intWht.name && pv26.name == TdGlobal.pv.name

def plan : YearPlan :=
  { year := 2026,
    pit := .same "CGI art. 1 IV–V (LF 2026 art. 3) : barème annuel du travail sur le revenu net ; CGI arts. 9 II, 47 et 48 I ; revenus mobiliers nets ordinaires 15 % ; CGI art. 45, 1° et 18° (LF 2026 arts. 5, 8) : pensions et salaires des personnes répondant à la définition du handicap exonérés",
    families := fun name => if name == TdGlobal.vat.name then
      .same "LF 2026 arts. 32 et 73 : taux normal de TVA et centimes inchangés"
      else if name == DrinkDuty.family.name then .same "LF 2026 art. 44, applicable au 1er janvier 2026"
      else if name == TdGlobal.ircm.name then .replace [ircm26]
      else if name == TdGlobal.intWht.name then .replace [intWht26]
      else if name == TdGlobal.pv.name then .replace [pv26]
      else .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["TD: ordinary VAT, annual ordinary wage taxation, pension and qualifying disability wage exemptions, and annual ordinary interest/dividend rate verified; other 2026 rules carried forward unverified"],
    keepUnsupported := true }
def model : GlobalModel := MilkDuty.attach (TrainingCredit.attach (NewEnterprise.attach 2026 (Housing.attach 2026 (OutboundDividend.attach ((DrinkDuty.attach (withServices 2026)).forYear plan))))) |> ExportScope.attach |> AlcoholEntry.attach |> WageItems.attach |> PublicInterest.attach 2026 |> PrivatePropertySale.attach 2026 |> IndividualRetail.attach 2026 |> PrivateRent.attach 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == 2026
#guard (baseline.families.filter plan.isUnknown).isEmpty
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard TdGlobal.model.families.all fun f => (f.name == TdGlobal.vat.name) == (f.id == some TdGlobal.FamilyIds.fam5111TaxeSurLaValeurAjouteeCentimesAdd)
#guard model.families.all fun f => (f.name == TdGlobal.vat.name) == (f.id == some TdGlobal.FamilyIds.fam5111TaxeSurLaValeurAjouteeCentimesAdd)
end TdGlobal.Y2026

namespace TdGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end TdGlobal
