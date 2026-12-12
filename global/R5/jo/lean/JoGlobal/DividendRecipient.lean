import JoGlobal.CxeConcepts

/-!
# Jordan: dividend recipient condition, generated from owners/JO/generator/dividend_recipient.json
Income Tax Law34/2014 amended38/2018 art4(a)(8), both2025/2026, national Jordanian law.
Official Arabic: "أرباح الحصص والأسهم التي توزعها كل من الشركات ذات المسؤولية المحدودة وشركات التوصية البسيطة وشركات التضامن والشركات المساهمة العامة و الخاصة المقيمة في المملكة باستثناء التوزيعات المتأتية للبنوك وشركات الاتصالات الاساسية وشركات تعدين المواد الاساسية وشركات التأمين وشركات إعادة التأمين وشركات الوساطة المالية والشركات المالية والاشخاص الاعتباريين الذين يمارسون انشطة التأجير التمويلي".
https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل; held page1 captured2026-11-20, footer2026-11-16.
SHA256087138529bea8edacb2d02ab109f2477a4d7129717be57c748d03e685f92eac4.
The exception describes receiving sectors. Existing generic company flags state that activity.
Existing telecomEnergy alone denotes basic telecommunications; electricity uses precise flags. Foreign dividend rule and company taxable-profit/rate calculations unchanged.
-/

namespace JoGlobal.DividendRecipient
open TaxKernel TaxKernel.Global

def recipientParams (p : CxeConcepts.P) (g : CanonGlobal) : CxeConcepts.P :=
  if g.entity == .company && ["bank", "telecomEnergy", "mining", "financial", "insurance"].any g.company.flags.contains then
    { p with div := p.div.map fun r => { r with tiers := [], listedTiers := [], unlistedTiers := [] } }
  else p

def wrap (p : CxeConcepts.P) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (fun f =>
      { f with run := fun args g prev => (CxeConcepts.wrapF (recipientParams p g) f).run args g prev })
      ++ [{ (CxeConcepts.extra p) with run := fun args g prev =>
        (CxeConcepts.extra (recipientParams p g)).run args g prev }] }

def wrapD (d : DatedModel) : DatedModel :=
  { base := wrap CxeConcepts.params d.base, years := d.years.map (wrap CxeConcepts.params26) }

end JoGlobal.DividendRecipient
