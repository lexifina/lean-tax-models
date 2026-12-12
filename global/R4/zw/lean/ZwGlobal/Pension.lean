import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ZwGlobal.Pension
open Lean TaxKernel TaxKernel.Global

def exemption (adult : Adult) (facts : Json) : Int :=
  let age := ((facts.getObjVal? TaxKernel.K.«ageBeforeAssessmentYear».name) >>= Json.getNat?).toOption.getD 0
  let fromFund := ((facts.getObjVal? TaxKernel.K.«pensionFromFundOrRevenue».name) >>= Json.getInt?).toOption.getD 0
  if age ≥ 55 && 0 < fromFund && fromFund ≤ adult.pension then fromFund else 0

def withExemption (model : GlobalModel) : GlobalModel :=
  { model with pit := fun args canon =>
      let facts := TaxKernel.K.«adults».arr canon.raw
      let adults := canon.adults.zipIdx.map fun (adult, index) =>
        let entry := facts[index]?.getD Json.null
        let exempt := exemption adult entry
        let pension := adult.pension - exempt
        ({ adult with pension }, if exempt == 0 then entry else entry.setObjVal! TaxKernel.K.«pension».name (toJson pension), exempt)
      let exempt := adults.foldl (fun total adult => total + adult.2.2) (0 : Int)
      if exempt == 0 then model.pit args canon else
      let raw := canon.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (adults.map (·.2.1)).toArray)
      let adjusted := { canon with adults := adults.map (·.1), raw }
      let result := model.pit args adjusted
      let detail := (result.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«exemptPension».name (toJson exempt)
      result.setObjVal! TaxKernel.K.«detail».name (detail.setObjVal! TaxKernel.K.«exemptPensionStatute».name (toJson
        "Income Tax Act [Chapter 23:06] s. 14(1), Third Schedule para. 6(h): a pension paid from a pension fund or the Consolidated Revenue Fund to a taxpayer who attained the age of 55 years before the commencement of the year of assessment")) }

def dated (model : DatedModel) : DatedModel :=
  { base := withExemption model.base, years := model.years.map withExemption }

end ZwGlobal.Pension
