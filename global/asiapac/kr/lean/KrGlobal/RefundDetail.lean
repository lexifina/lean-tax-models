import KrGlobal.Model
import TaxKernel.Global2.MultiYear

/-! # National income tax before refundable incentives

STA arts. 100-7(4), 100-8(1), 100-31(1): "이미 납부한 ... 소득세액으로 본다",
"근로장려금을 환급세액으로 하여 ... 환급한다"; the child incentive uses the same provisions.
This subtotal follows all household adjustments on both year keys. No entitlement amount changes.
Held official text, URL, version and hash
-/
namespace KrGlobal.RefundDetail
open TaxKernel TaxKernel.Global Lean

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      match j.getObjVal? "incomeTax" with
      | .error _ => j
      | .ok _ =>
        let d := j.getObjValD "detail"
        let before := jInt j "incomeTax" + jInt d "earnedIncomeTaxCredit_geunroJangryeogeum"
          + jInt d "childTaxCredit_janyeoJangryeogeum"
        j.setObjVal! "detail" (d.setObjVal! "nationalIncomeTaxBeforeRefunds" (toJson before)) }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.RefundDetail
