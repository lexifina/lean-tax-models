import VnGlobal.OwnerRent26
import TaxKernel.Keys
import VnGlobal.FamilyIds

/-!
# Viet Nam 2026: small domestic-enterprise income exemption

Law 09/2026/QH16 art. 3 adds CIT Law art. 4(14a): "Thu nhập của doanh nghiệp,
tổ chức được thành lập theo quy định của pháp luật Việt Nam có tổng doanh thu
năm từ mức quy định của Chính phủ trở xuống được miễn thuế thu nhập doanh
nghiệp". Art. 5(2) applies from 1 January 2026. Enacted 24 April 2026,
official Gazette 286, 27 May 2026; held `y2026/workB/fetch/vn/l09_2026.pdf`,
SHA256 3499f857fb0630353fc6cfaadc6e04997b273537013346f629aae3170b734da2;
https://congbaocdn.chinhphu.vn/180507251028987904/2026/5/27/469536-1779329464_v1_1779843299_signed.pdf

Decree 141/2026/NĐ-CP art. 2 inserts Decree 320/2025 art. 4(15):
"có tổng doanh thu năm từ 01 tỷ đồng trở xuống" and defines that total as
preceding-period sales and services, financial revenue and other income. Its
art. 2(d) excludes a subsidiary or related enterprise when a related enterprise
does not meet the exemption: "không áp dụng ... công ty con hoặc công ty có
quan hệ liên kết mà doanh nghiệp trong quan hệ liên kết không phải là doanh
nghiệp đáp ứng điều kiện miễn thuế". Art. 3 makes the decree effective
1 January 2026. Dated 29 April 2026, official Gazette 272, 14 May 2026;
fetched `jobs/ownvn/nd141_2026.pdf`, SHA256
5336a6dcbffc1a6ddff8e2629033dd0b02867f2d6ec12f7e9d2b69c237fac50f;
https://congbaocdn.chinhphu.vn/180507251028987904/2026/5/14/469455-1778231931_v1_1778720623_signed.pdf

Conditions: 2026 tax period; company incorporated under Vietnamese law;
preceding-period total annual revenue at most VND 1 billion; related-company
exception; whole income exempt. The model's established `company.turnover`
convention stands for preceding-period total annual revenue when explicitly
supplied. `company.flags` contains `nonQualifyingAffiliate` when the exception
is known. The domestic-incorporation and total-revenue assumptions are listed
in `unsupported`; newly formed companies, shortened prior periods and
corporate restructurings need separate facts. Withholding on payments abroad
remains charged. This is a national rule.
-/

namespace VnGlobal.OwnerCit26
open TaxKernel TaxKernel.Global Lean

def hasTurnover (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => match j.getObjVal? TaxKernel.K.«turnover».name with
    | .ok (.num _) => true
    | _ => false
  | _ => false

def exempt (g : CanonGlobal) : Bool :=
  g.entity == .company && hasTurnover g &&
    decide (0 <= g.company.turnover) && decide (g.company.turnover <= 1000000000) &&
    !(g.company.flags.contains "nonQualifyingAffiliate")

def exemptionStatute : String :=
  "Luật 09/2026/QH16 Điều 3, 5(2); Nghị định 141/2026/NĐ-CP Điều 2 (bổ sung Nghị định 320/2025 Điều 4(15)), Điều 3: Vietnamese domestic enterprise, preceding-period total annual revenue at most VND 1 billion, except nonqualifying affiliate"

def amendFamily (f : Family) : Family :=
  { f with run := fun args g prior =>
      let charges := f.run args g prior
      if !exempt g then charges else charges.map fun c =>
        if c.oecd == .cit && c.bearer == .entity then
          charge .cit c.tax c.base (fun _ => 0) (fun _ => 0)
            (event := c.event) (eventTag := c.eventTag) (level := c.level) (bearer := c.bearer)
            (statute := exemptionStatute)
        else c }

def amend (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id == some VnGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then amendFamily f else f,
    unsupported := fun args g => m.unsupported args g ++
      (if exempt g then
         ["2026 CIT exemption assumes company.turnover is the preceding tax period's total sales, financial and other revenue and the enterprise is incorporated in Vietnam; nonQualifyingAffiliate flags the statutory group exception"]
       else if g.entity == .company && !hasTurnover g then
         ["2026 CIT exemption not assessed without preceding-period total annual revenue"]
       else []) }

def dated : DatedModel := { OwnerRent26.dated with years := OwnerRent26.dated.years.map amend }

end VnGlobal.OwnerCit26
