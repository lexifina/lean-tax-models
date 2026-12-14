import ThGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import ThGlobal.FamilyIds

/-!
# Thailand 2025: corporate income tax and withholding on foreign companies (1200)

Revenue Code: the official text on rd.go.th was not read for this package (B, rates from the RD tables).
* **s. 67 + Royal Decree No. 530 (B.E. 2554, extended)**: 20 % of net profit; SMEs (paid-up ≤ 5 m baht, revenue ≤ 30 m;
  flag `sme`): 0 % to 300,000, 15 % to 3 m, 20 % above (`citSme`).
* **s. 70**: foreign juristic companies not carrying on business in Thailand: 15 % on s. 40 (2)-(6) income (interest,
  royalties, services), 10 % on dividends (Royal Decree).
-/

namespace ThGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Corporate income tax",
    sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "ประมวลรัษฎากร มาตรา 67; บัญชีอัตราภาษีเงินได้ (2) (ก) ร้อยละ 20 (พ.ร.บ. แก้ไขเพิ่มเติมประมวลรัษฎากร (ฉบับที่ 42) พ.ศ. 2559)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1000, statute := "ประมวลรัษฎากร มาตรา 70; บัญชีอัตราภาษีเงินได้ (2) (ค): เงินได้ตามมาตรา 40 (4) (ข) ร้อยละ 10" },
      { kind := .interest, rateBp := 1500, statute := "ประมวลรัษฎากร มาตรา 70; บัญชีอัตราภาษีเงินได้ (2) (ข): ร้อยละ 15 (มาตรา 40 (4) (ก))" },
      { kind := .royalty, rateBp := 1500, statute := "ประมวลรัษฎากร มาตรา 70; บัญชีอัตราภาษีเงินได้ (2) (ข): ร้อยละ 15 (มาตรา 40 (3))" },
      { kind := .services, rateBp := 1500, statute := "ประมวลรัษฎากร มาตรา 70; บัญชีอัตราภาษีเงินได้ (2) (ข): ร้อยละ 15 (มาตรา 40 (2), paid from or in Thailand)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citSme : CorpRegime := { name := "Corporate income tax (SME)", sched := Schedule.ofList [(0, 0), (300000, 1500), (3000000, 2000)] }

-- provenance: property (well-formedness of the parameter record)
theorem citSme_valid : TaxKernel.Global.CorpRegime.wf citSme = true := by decide

/- G-gft2-TH (30 Nov 2026). พระราชกฤษฎีกาออกตามความในประมวลรัษฎากร ว่าด้วยการลดอัตราและยกเว้นรัษฎากร (ฉบับที่ 530)
พ.ศ. 2554 as amended (rd.go.th/28271.html, read 30 Nov 2026):
มาตรา 6: "เฉพาะบริษัทหรือห้างหุ้นส่วนนิติบุคคลซึ่งมีทุนที่ชำระแล้วในวันสุดท้ายของรอบระยะเวลาบัญชี ไม่เกินห้าล้านบาทและมีรายได้จาก
การขายสินค้าและการให้บริการในรอบระยะเวลาบัญชีไม่เกินสามสิบล้านบาท"; (3) (ข) (RD 603, พ.ศ. 2559): "ร้อยละสิบห้าของกําไรสุทธิ
เฉพาะส่วนที่เกินสามแสนบาท แต่ไม่เกินสามล้านบาท และร้อยละยี่สิบของกําไรสุทธิ สําหรับกําไรสุทธิเฉพาะส่วนที่เกินสามล้านบาทขึ้นไป
สําหรับรอบระยะเวลา บัญชีที่เริ่มในหรือหลังวันที่ 1 มกราคม พ.ศ. 2560 เป็นต้นไป"; มาตรา 7 (2) (RD 564): the first 300 000 baht
of net profit exempt for accounting periods from 1 January 2013. Revenue from sales of goods and services is read as
`company.turnover` (stated, or the `sme` flag); paid-up capital at the period end as `company.paidUpCapital` (not
stated: taken as within 5 m baht). `company.flags` "notSme" excludes. มาตรา 8 (never above either limit in any period
from 2012) is not distinguished. -/
def smeApplies (g : CanonGlobal) : Bool :=
  (g.company.flags.contains "sme" || decide (0 < g.company.turnover))
    && decide (g.company.turnover ≤ 30000000)
    && decide (TaxKernel.K.«paidUpCapital».int (g.raw.getObjValD TaxKernel.K.«company».name) 0 ≤ 5000000)
    && !g.company.flags.contains "notSme"

def citFor (g : CanonGlobal) : CorpRegime := if smeApplies g then citSme else cit

def citStatuteFor (g : CanonGlobal) : String :=
  if smeApplies g then "พระราชกฤษฎีกา (ฉบับที่ 530) พ.ศ. 2554 มาตรา 6 (3) (ข) (ฉบับที่ 603), มาตรา 7 (2) (ฉบับที่ 564): SME (paid-up capital not above 5 m baht, revenue not above 30 m baht): 0 % to 300 000, 15 % to 3 m, 20 % above"
  else citStatute

/-- Extra deductions (income tax exemptions equal to a share of the outlay) of two Royal Decrees of B.E. 2569 (2026),
read in the Royal Gazette copies published by the Revenue Department (rd.go.th, dc805.pdf and dc808.pdf):
* No. 805 (Gazette 2 March 2569) s. 4: companies are exempt on income equal to "ร้อยละห้าสิบ" (50 %) of what is paid for
  investment in high-efficiency machinery or equipment, or energy-conservation materials or equipment, certified with
  the five-star energy label, from the day the decree takes effect to 31 December B.E. 2571 (s. 5: paid to a VAT
  registrant against an electronic tax invoice). Input `company.thFiveStarEquipmentCost`.
* No. 808 (Gazette 12 October 2569) ss. 4-5: income equal to "ร้อยละหนึ่งร้อย" (100 %) of the outlay from 1 January
  B.E. 2569 to 31 December B.E. 2570 on e-tax invoice / e-receipt and e-withholding systems
  (`company.thEtaxSystemInvestment`); s. 7: the same for service fees paid to the licensed service providers
  (`company.thEtaxServiceFees`).
The stated profit is the profit before these exemptions. -/
def decreeExemptions (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let p (k : String) : Int := let v := intField co k 0; if v > 0 then v else 0
  (if g.year ≥ 2026 && g.year ≤ 2028 then p "thFiveStarEquipmentCost" * 50 / 100 else 0)
  + (if g.year ≥ 2026 && g.year ≤ 2027 then p "thEtaxSystemInvestment" + p "thEtaxServiceFees" else 0)

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some ThGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(citFor g).citCharge { g.company with profit := g.company.profit - decreeExemptions g }
           (citStatuteFor g ++ (if decreeExemptions g > 0 then s!"; Royal Decrees No. 805 s. 4 and No. 808 ss. 4, 5, 7 (B.E. 2569): income exempt {decreeExemptions g} (50 % of five-star energy-efficient equipment, 100 % of e-tax system outlay and service fees)" else ""))]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["the top-up tax (Emergency Decree B.E. 2567) not modelled"] else [])
  ++ (if smeApplies g then ["SME rates (RD 530 s. 6-8): turnover taken as revenue from sales of goods and services; paid-up capital from paidUpCapital (not stated: taken as within 5 m baht); the any-period test of s. 8 not distinguished"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 200000
#guard citSme.citTax { profit := 1000000 } == 105000
#guard wht.amount { kind := .dividend, amount := 1000 } == 100
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000 } == 150

/- "paid-in capital not exceeding 5 million Thai baht (THB) ... and income ... not exceeding THB 30 million": "0 to 300,000 0; 300,001 to 3 million 15; Over 3 million 20" (PwC Thailand, Corporate - Taxes on corporate income, last reviewed 24 Aug 2026). Bands only; the eligibility tests are not part of citSme. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Thailand, 2026)
#guard citSme.sched == Schedule.ofList [(0, 0), (300000, 1500), (3000000, 2000)]

end ThGlobal.Corporate
