import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Bahrain property registration fee (family 4400; 2025 and 2026 model keys)

Primary official source: Bahrain Law No. 13/2013, art. 50 First, at the LLOC Arabic page
https://www.lloc.gov.bh/Legislation/HTM/K1313 (fetched 2026-11-26, HTTP 200, SHA-256
69201d76cc6c2c14a485e7924a08f8b5b28b2c27273f0a6eaa967b4813df5575; held as
global/R5/bh/law/K1313_LLOC_ar_2026-11-26.html). The current SLRB fees page
https://www.slrb.gov.bh/ar/services-fees (fetched 2026-11-26, HTTP 200, SHA-256
e70257e121646a237b06ef6922f28a611f9cd16d9d7eccfe4aeb23c2d0ff0e09) states the current sale fee.

The law says art. 50 First: “رسم قيد عقد البيع 2% (اثنان بالمائة) من قيمة العقار، ويخصم 15% من رسم قيد العقد إذا تم القيد خلال 60 يوماً من تاريخ إجراء البيع.” Art. 34 says: “ويخفض رسم قيد المحرر في السجل العقاري بنسبة 15% (خمسة عشر بالمائة) إذا قدم المحرر الموثق لقيده في السجل خلال شهرين من تاريخ توثيقه، وللرئيس بقرار مسبب مد هذه المدة شهرين آخرين إذا أُبديت أعذار مقبولة.” The current SLRB page states: “يحصل رسم وقدرة 2% من قيمة العقار مع التخفيض الى 1.7 % في حال تم تقديم طلب التسجيل خلال ستين يوماً من تاريخ توثيق عقد البيع.” Art. 50 and art. 34 state different timing triggers. The model uses the standard fee and does not calculate the conditional reduction because sale, notarization and filing dates are not input.

For the charge base, art. 53 says “يقدر الرسم النسبي على أساس قيمه العقار وقت توثيق العقد” and specifies contract/judgment values for state-property and judicial sales. Art. 54 begins “يحصل الرسم النسبي على أساس الثمن أو المقابل المبين في المحرر الموثق أو الحكم القضائي” and requires inquiry and referral when actual value is higher. higherOfAssessed uses the supplied assessed value as a proxy; it does not model that inquiry/referral or classify the art. 53 special sales.

Art. 50 Second sets swaps at “2% (اثنان بالمائة) من قيمة أكبر البدلين” with “طرفا المقايضة متضامنين”; this branch is not computed. Art. 50 Third charges “خمسة دنانير” for royal gifts, spouse/relative gifts through the fourth degree (“الهبات بين الأزواج والأقارب حتى الدرجة الرابعة”), and gifts whose property value “لا تتجاوز فيها قيمة العقار الموهوب خمسين ألف دينار”; gifts above that limit are “2% (اثنان بالمائة) من قيمة العقار.” Gift registration charges are not computed. These quoted terms correct the prior warning's unsupported addition of a non-relative condition.

Art. 59 lists transaction exemptions in clauses 1 and 3–10: transfers to the State; qualifying premises for foreign governments with reciprocity; transfers to awqaf/charities; Housing Bank-financed purchases within the loan; persons covered by a Royal Order or Prime Minister decision; authorized bank ownership; transfers between companies with the same partners; deceased-to-heirs-company transfers; and transfers by an individual to a wholly owned or qualifying relatives' company. Clause 2 concerns copies/certificates requested by public bodies. None is tested by the purchase input. Art. 51 advance collection is not used to determine the fee amount.

Year status: the 2025 key uses Law 13/2013 art. 50 First; the current SLRB page fetched 2026-11-26 confirms the 2026 standard fee and its conditional reduction. Both keys now use the standard 2% fee, with no date-based reduction. The full art. 34/art. 59 amendment chain remains open.

Condition mapping: the model charges purchase records classified as real estate and uses the record's price/assessed inputs; the standard fee is modeled; the timing-based reduction is not calculated because sale, notarization and filing dates are not inputs. It does not calculate filing/notarization dates or art. 34 extensions, art. 53 special-sale bases, the art. 54 valuation process, art. 59 transaction exemptions, swap liability, or the art. 50 Third gift brackets. Missing conditions remain diagnostic warnings, not inferred facts.
-/

namespace BhGlobal
open TaxKernel TaxKernel.Global R5Common

def registration : TransferDuty := { name := "Sale agreement registration fee", sched := Schedule.flat 200, higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem registration_valid : TaxKernel.Global.TransferDuty.wf registration = true := by decide

def transfers : Family :=
  { name := "4400 property registration fee", covers := [.transactions],
    run := fun _ g _ => registration.charges g.purchases "Property Registration Law (Law 13/2013) arts. 34, 50 First, 53-54; LLOC Arabic art. 50 First: “رسم قيد عقد البيع 2% (اثنان بالمائة) من قيمة العقار، ويخصم 15% من رسم قيد العقد إذا تم القيد خلال 60 يوماً من تاريخ إجراء البيع.” LLOC K1313 fetched 2026-11-26, SHA-256 69201d76cc6c2c14a485e7924a08f8b5b28b2c27273f0a6eaa967b4813df5575; current SLRB fees page (fetched 2026-11-26, SHA-256 e70257e121646a237b06ef6922f28a611f9cd16d9d7eccfe4aeb23c2d0ff0e09): “يحصل رسم وقدرة 2% من قيمة العقار مع التخفيض الى 1.7 % في حال تم تقديم طلب التسجيل خلال ستين يوماً من تاريخ توثيق عقد البيع.” The standard fee is used for both keys; the conditional reduction is not calculated because transaction dates are absent. Full art. 34/59 amendment history is not audited." }

def transfersUnsupported (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind.isRealEstate) then
    ["registration fee: the timing-based reduction is not calculated; sale, notarization and filing dates and any art. 34 extension are not inputs",
     "registration fee: art. 53 government-property/judicial-sale base and art. 59 transaction exemptions are not tested"] else [])
  ++ (if g.transfers.any (·.kind == .gift) then ["gift registration fee (art. 50 Third: royal, spouse/relative-through-fourth-degree, and property-value categories) not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard registration.amount { kind := .home, price := 100000 } == 2000
#guard registration.amount { kind := .home, price := 100000, assessed := 120000 } == 2400

end BhGlobal
