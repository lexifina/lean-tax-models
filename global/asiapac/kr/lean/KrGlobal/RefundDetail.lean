import KrGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # 근로장려금 and 자녀장려금 as separate payments; national income tax floored at the 결정세액

STA (조세특례제한법, Law21138, 2025-11-11) art. 100-7(4): "결정된 근로장려금은 … 이미 납부한 해당 소득세 과세기간의
소득세액으로 본다"; art. 100-8(1): "결정된 근로장려금을 환급세액으로 하여 「국세기본법」 제51조를 준용하여 환급한다";
art. 100-31(1): the same provisions apply to 자녀장려금 ("근로장려금"은 "자녀장려금"으로 본다).
The incentives are paid by the NTS as a refund; they do not reduce the 결정세액, which 소득세법 §61 keeps at or above zero.
So on both year keys: `incomeTax` = 결정세액 + 분리과세 withholding (the household line before the incentives were netted),
`benefits` = 아동수당 + 근로장려금 + 자녀장려금 (paid amounts), and the take-home total is unchanged.
`detail.nationalIncomeTaxBeforeRefunds` = `incomeTax`. No entitlement amount changes.
Held official text, URL, version and hash: global/owners/KR/sources/refund_classification.json.
-/
namespace KrGlobal.RefundDetail
open TaxKernel TaxKernel.Global Lean

/-- (income tax, benefits) after moving the incentives from the tax line to the payment line. -/
def separate (netTax eitc ctc ben : Int) : Int × Int := (netTax + eitc + ctc, ben + eitc + ctc)

/- provenance: arithmetic from STA 100-7(4)/100-8(1): wages 20,000,000, one earner, 2 children (model run 2025):
   결정세액 14,460; 근로장려금 1,900,000; 자녀장려금 2,000,000; 아동수당 2,400,000. Netted line -3,885,540. -/
#guard separate (-3885540) 1900000 2000000 2400000 = (14460, 6300000)
/- no incentives: nothing moves -/
#guard separate 500000 0 0 0 = (500000, 0)
/- take-home is unchanged: tax rises and benefits rise by the same amount -/
#guard (separate (-914817) 1200000 1153821 0).2 - (separate (-914817) 1200000 1153821 0).1 = 0 - (-914817)

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      match j.getObjVal? TaxKernel.K.«incomeTax».name with
      | .error _ => j
      | .ok _ =>
        let d := j.getObjValD TaxKernel.K.«detail».name
        let (tax, ben) := separate (TaxKernel.K.«incomeTax».int j)
          (TaxKernel.K.«earnedIncomeTaxCredit_geunroJangryeogeum».int d)
          (TaxKernel.K.«childTaxCredit_janyeoJangryeogeum».int d) (TaxKernel.K.«benefits».int j)
        ((j.setObjVal! TaxKernel.K.«incomeTax».name (toJson tax)).setObjVal! TaxKernel.K.«benefits».name (toJson ben)).setObjVal!
          TaxKernel.K.«detail».name (d.setObjVal! TaxKernel.K.«nationalIncomeTaxBeforeRefunds».name (toJson tax)) }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.RefundDetail
