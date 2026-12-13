import SdGlobal.Sub
import SdGlobal.Model
import SdGlobal.CxeConcepts
import SdGlobal.HouseholdConcepts
import TaxKernel.Global2

/-! # SD: 2026 year key
Standard retail clothing VAT and the ordinary vehicle capital-gains schedule use 2026 authority publications.
-/
namespace SdGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := (SdGlobal.HouseholdConcepts.model (SdGlobal.CxeConcepts.wrapM SdGlobal.model))
def consumption26 : Family :=
  { consumption with run := fun args global prior =>
      let standard := "Taxation Chamber notice, 28 Mar 2026, applying VAT Act art. 22: وبنسبة ثابتة قدرها (١٧٪)"
      let exemption := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(a)(vi)"
      let clinical := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(b)(iv)"
      let education := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(b)(iii) and VAT Regulations reg. 32(xvii)"
      let bank := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(b)(i) and VAT Regulations reg. 32(xv)"
      let securities := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(b)(i) and VAT Regulations reg. 32(xv) to classified sales of shares and bonds"
      let insurance := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(b)(ii) and VAT Regulations reg. 32(xvi)"
      let food := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(a)(ii), (vii), (viii)"
      let butter := "Taxation Chamber VAT guidance, 27 April 2026, applying VAT Regulations reg. 32(v) to non-imported dairy butter"
      let livestock := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Regulations reg. 32(ii) to livestock and meat"
      let livestockProducts := "Taxation Chamber VAT guidance, 5 May 2026, applying the VAT Regulations reg. 32(ii) exclusions for raw and tanned hides, wool and hair"
      let yarn := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Regulations reg. 32(ii) to manufactured wool and animal-hair yarn"
      let fishProducts := "Taxation Chamber VAT guidance, 5 May 2026, confirming the exclusion of canned and manufactured fish from the fish exemption"
      let freshFish := "Taxation Chamber VAT guidance, 5 May 2026, confirming the fresh fish exemption under VAT Regulations reg. 32(iv)"
      let bread := "Taxation Chamber VAT guidance, 5 May 2026, confirming the bread exemption"
      let eggs := "Taxation Chamber VAT guidance, 5 May 2026, confirming the poultry-egg exemption"
      let flour := "Taxation Chamber VAT guidance, 5 May 2026, confirming the locally produced flour exemption"
      let dairy := "Taxation Chamber VAT guidance, 5 May 2026 (Arabic) and 27 April 2026 (English), confirming the exemption for non-imported dairy under VAT Regulations reg. 32(v)"
      let poultry := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Regulations reg. 32(iii) to live adult poultry"
      let chicks := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Regulations reg. 32(iii) to live poultry chicks"
      let agriculture := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(a)(iii)–(v) and VAT Regulations reg. 32(vi), (viii), (ix) to classified agricultural inputs"
      let produce := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 37(1)(a)(i) and VAT Regulations reg. 32(i) to agricultural products sold in their natural state and produced domestically"
      let registered := "Taxation Chamber VAT guidance, 5 May 2026, applying VAT Act art. 16(2) to effective voluntary registration"
      let evidence := "; ".intercalate (
        (if registeredDomesticSales global then
          (if (taxableCompanySales global).isEmpty then [] else [standard]) ++ [registered] ++
            (if companyHasProduct global exemptFreshFish then [freshFish] else []) ++
            (if companyHasProduct global exemptBread then [bread] else []) ++
            (if companyHasProduct global exemptPoultryEggs then [eggs] else []) ++
            (if companyHasLocalFlour global then [flour] else []) ++
            (if companyHasLocalDairy global then [dairy] else [])
          else if (originLines global).any (fun ((spend, facts), line, _) => standardRatedRetail spend facts line) then [standard] else []) ++
        (if companyHasProduct global standardLivestockProduct ||
            (consumptionX global).any (fun (spend, facts) => taxableLivestockProduct spend facts) then [livestockProducts] else []) ++
        (if (registeredDomesticSales global && (companySaleLines global).any livestockYarn) ||
            (originLines global).any (fun (_, line, _) => livestockYarn line) then [yarn] else []) ++
        (if companyHasProduct global standardFishProduct ||
            (consumptionX global).any (fun (spend, facts) => taxableFishProduct spend facts) then [fishProducts] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global classifiedMedicine) ||
            global.consumption.any (fun spend => spend.good == .medicines) then [exemption] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global clinicalService) ||
            global.consumption.any (fun spend => spend.good == .health) then [clinical] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global cashFinanceService) ||
            (consumptionX global).any (fun (spend, facts) => cashFinanceService spend.good facts.sub) then [bank] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global providerSecuritiesSale) ||
            (consumptionX global).any (fun (spend, facts) => providerSecuritiesSale spend.good facts.sub) then [securities] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global licensedPremium) ||
            (consumptionX global).any (fun (spend, facts) => licensedPremium spend.good facts.sub) then [insurance] else []) ++
        (if (registeredDomesticSales global && companyHasLicensedEducation global) ||
            (originLines global).any (fun ((spend, _), line, _) => licensedEducation spend.good line) then [education] else []) ++
        (if global.consumption.any (fun spend => spend.good == .food) then [food] else []) ++
        (if (consumptionX global).any (fun (spend, facts) => spend.good == .food && SdGlobal.SdSub.ofText facts.sub == SdGlobal.SdSub.«butter») then [butter] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global livestockOrMeat) ||
            (consumptionX global).any (fun (spend, facts) => livestockOrMeat spend.good facts.sub) then [livestock] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global adultPoultry) ||
            (consumptionX global).any (fun (spend, facts) => adultPoultry spend.good facts.sub) then [poultry] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global poultryChicks) ||
            (consumptionX global).any (fun (spend, facts) => poultryChicks spend.good facts.sub) then [chicks] else []) ++
        (if (registeredDomesticSales global && companyHasProduct global (fun good sub => (agriculturalInputExemption good sub).isSome)) ||
            (consumptionX global).any (fun (spend, facts) => (agriculturalInputExemption spend.good facts.sub).isSome) then [agriculture] else []) ++
        (if (registeredDomesticSales global && companyHasLocalProduce global) ||
            (originLines global).any (fun ((spend, facts), line, _) => naturalProduce global spend facts line) then [produce] else []))
      (consumption.reuse 2026 evidence).run args global prior }
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun name =>
      if name == consumption.name then
        .replace [consumption26]
      else if name == capital.name then
        .same "Taxation Chamber guidance updated 27 Apr 2026, Capital Gains Tax Act 1986 art. 9 and linked Schedule II (2% of gain)"
      else if name == social.name then
        .same "carried forward from Social Insurance Act 1990 arts. 4(1), 6, 25(1)–(2), 41(a), 56(a)(i) (17% employer share; corroborated by ISSA Africa table up-to-date July 2024); 2016 Act full text and 2026 Council of Ministers rate resolutions unverified (Y26 y26b)"
      else .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["SD: standard retail VAT verified for 2026; other carried rules unverified (Y26 y26b)"],
    keepUnsupported := true,
    unsupported := fun _ global =>
      if (global.entity == .household &&
          (originLines global).any (fun ((spend, facts), _, _) => telecomService spend.good facts.sub)) ||
          (global.entity == .company && companyHasProduct global telecomService) then
        ["5111 VAT: the 2026 telecom-service rate has not been verified; classified telecom services are not priced"]
      else [] }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == 2026
#guard (baseline.families.filter plan.isUnknown).isEmpty
end SdGlobal.Y2026

namespace SdGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end SdGlobal
