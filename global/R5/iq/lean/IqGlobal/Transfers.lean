import TaxKernel.Global
import R5Common

/-!
# Iraq 2025 & 2026: tax on the transfer of ownership of real estate (ضريبة نقل ملكية العقار, 4400)

Law No. 48 of 2015 Amending Income Tax Law No. 113 of 1982 (*Al-Waqai' Al-Iraqiyya* Issue No. 4391 of 28/12/2015,
promulgated 6/12/2015; official GCT PDF `https://tax.mof.gov.iq/uploads/Najwan/law/توجيهات وضوابط تطبيق القانون رقم 48 لسنة 2015 - Copy 1.pdf`,
held `owners/IQ/law/iq_law48_2015_itl_amend.pdf`, SHA-256 `9b637e7824df023fe3ec645c3db4dc42c21628e636bad4b7726255c807f66914`;
confirmed in force on GCT legislation page 2113 and GCT transfer controls post 3598 of 6/5/2026):
* art. 3: «يلغى قرار مجلس قيادة الثورة المنحل رقم (120) في 27/6/2002» (repeals RCC Decision No. 120 of 2002);
* art. 1 First (adding art. 2(4) of Income Tax Law No. 113 of 1982): progressive tax on the property value assessed
  under Law No. 85 of 1978 **or the consideration, whichever is higher**, **on the owner** (transferor) on any transfer
  of ownership or right of disposal:
  - (أ) «يعفى من الضريبة اول (50,000,000) خمسين مليون دينار من قيمة العقار المقدرة أو بدله ويوزع هذا المبلغ على الشركاء
    وفق حصصهم إذا كان العقار مملوكا على وجه الشيوع»: the first **IQD 50 000 000** is exempt;
  - (ب) «يخضع إلى الضريبة ما زاد على مبلغ الإعفاء المنصوص عليه في (أ) من هذه الفقرة وفق النسب الآتية»:
    **3 %** up to 50 000 000, **4 %** above 50 000 000 to 100 000 000, **5 %** above 100 000 000 to 150 000 000,
    **6 %** above 150 000 000;
  - (ج) transfer of fractional shares: tax computed on the whole property and collected in proportion to the shares transferred;
  - (د) «تعفى معاملات الهبة الجارية بين الأصول والفروع والأشقاء أو بين الزوجين من الضريبة المفروضة بموجب أحكام هذه الفقرة»:
    gifts between ascendants, descendants, siblings, or spouses are exempt.
Model: each real-estate disposal (`d.kind.isRealEstate`), on the seller, base = `d.proceeds`. **Grade A**.
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

/-- ITL 113/1982 art. 2(4)(ب) (Law 48/2015 art. 1 First): progressive rates (bp) on the taxable excess over IQD 50M. -/
def transferBands (x : Int) : Int :=
  let x := pos x
  divR .down (min x 50000000 * 300 + pos (min x 100000000 - 50000000) * 400
    + pos (min x 150000000 - 100000000) * 500 + pos (x - 150000000) * 600) BP

def transfers : Family :=
  { name := "4400 ضريبة نقل ملكية العقار", covers := [.transactions],
    run := fun _ g _ =>
      (g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
        charge .transactions "ضريبة نقل ملكية العقار (المالك الناقل)" d.proceeds (fun b => pos (b - 50000000)) transferBands
          (event := s!"disposal {i + 1}") (onDisposal := true)
          (statute := "Income Tax Law 113/1982 art. 2(4)(a)-(b) as added by Law 48/2015 art. 1 First (repealing RCC decision 120/2002, art. 3): owner; first IQD 50 000 000 exempt; 3/4/5/6 % bands at 50/100/150 million on excess") }

def transfersUnsupported (g : CanonGlobal) : List String :=
  if g.disposals.any (fun d => d.kind.isRealEstate) then
    ["4400 real estate transfer tax (ITL 113/1982 art. 2(4), Law 48/2015): base = proceeds (Law 85/1978 assessed value if higher and co-ownership share under (a), (c) are not inputs of a disposal); gifts between ascendants, descendants, siblings or spouses (exempt under (d)) not distinguished"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard transferBands 50000000 == 1500000
#guard transferBands 120000000 == 4500000
#guard transferBands 200000000 == 9000000

end IqGlobal
