import TaxKernel.Global2

namespace ZwGlobal.Pension
open Lean TaxKernel TaxKernel.Global

def exemption (adult : Adult) (facts : Json) : Int :=
  let age := ((facts.getObjVal? "ageBeforeAssessmentYear") >>= Json.getNat?).toOption.getD 0
  let fromFund := ((facts.getObjVal? "pensionFromFundOrRevenue") >>= Json.getInt?).toOption.getD 0
  if age ≥ 55 && 0 < fromFund && fromFund ≤ adult.pension then fromFund else 0

def withExemption (model : GlobalModel) : GlobalModel :=
  { model with pit := fun args canon =>
      let facts := arrField canon.raw "adults"
      let adults := canon.adults.zipIdx.map fun (adult, index) =>
        let entry := facts[index]?.getD Json.null
        let exempt := exemption adult entry
        let pension := adult.pension - exempt
        ({ adult with pension }, if exempt == 0 then entry else entry.setObjVal! "pension" (toJson pension), exempt)
      let exempt := adults.foldl (fun total adult => total + adult.2.2) (0 : Int)
      if exempt == 0 then model.pit args canon else
      let raw := canon.raw.setObjVal! "adults" (Json.arr (adults.map (·.2.1)).toArray)
      let adjusted := { canon with adults := adults.map (·.1), raw }
      let result := model.pit args adjusted
      let detail := (result.getObjValD "detail").setObjVal! "exemptPension" (toJson exempt)
      result.setObjVal! "detail" (detail.setObjVal! "exemptPensionStatute" (toJson
        "Income Tax Act [Chapter 23:06] s. 14(1), Third Schedule para. 6(h): a pension paid from a pension fund or the Consolidated Revenue Fund to a taxpayer who attained the age of 55 years before the commencement of the year of assessment")) }

def dated (model : DatedModel) : DatedModel :=
  { base := withExemption model.base, years := model.years.map withExemption }

end ZwGlobal.Pension
