import VnGlobal.MF
import VnGlobal.FamilyIds

/-!
# Viet Nam 2026: individual immovable-property rental income

Law 109/2025/QH15 art. 7(4), enacted 10 December 2025, applies to resident
individual business income from tax period 2026 (art. 29(2)):
"Cá nhân cho thuê bất động sản, trừ hoạt động kinh doanh lưu trú, nộp thuế thu
nhập cá nhân được xác định bằng phần doanh thu vượt trên mức quy định tại
khoản 1 Điều này nhân (x) với thuế suất 5%."
Official Gazette 37, 22 January 2026, held copy
`y2026/workB/fetch/vn/l109.pdf`, SHA256
051955b8e3a4d53279736573e7ee3f258b4d973341b23abb473f3054161c74db;
https://congbaocdn.chinhphu.vn/180507251028987904/2026/1/24/109signed-17692403594311667615452.pdf

Law 09/2026/QH16 art. 1 delegates the exempt-revenue level to the Government;
art. 5(2) makes that change effective 1 January 2026. Official Gazette 286,
27 May 2026, held `y2026/workB/fetch/vn/l09_2026.pdf`, SHA256
3499f857fb0630353fc6cfaadc6e04997b273537013346f629aae3170b734da2;
https://congbaocdn.chinhphu.vn/180507251028987904/2026/5/27/469536-1779329464_v1_1779843299_signed.pdf

Decree 68/2026/NĐ-CP art. 4(4)(a), dated 5 March 2026, gives a single annual
deduction for all real-estate rental contracts: "tổng mức được trừ không quá
500 triệu đồng một năm đối với tất cả hợp đồng cho thuê bất động sản".
Decree 141/2026/NĐ-CP art. 1(1), dated 29 April 2026, changes that figure in
art. 4 to "01 tỷ đồng"; art. 3 makes it effective 1 January 2026. Official
Gazette PDFs, respectively SHA256
aa26c94d4591ba65552d08194a97da62b18ed1562892a8ec00b2b01fc5569ec9
and 5336a6dcbffc1a6ddff8e2629033dd0b02867f2d6ec12f7e9d2b69c237fac50f:
https://congbaocdn.chinhphu.vn/180507251028987904/2026/3/18/469047-1773796836_v1_1773803477_signed.pdf
https://congbaocdn.chinhphu.vn/180507251028987904/2026/5/14/469455-1778231931_v1_1778720623_signed.pdf

Conditions: resident individual and domestic immovable-property lease, excluding
accommodation services; gross annual rent of that person's leases; 2026 period.
The household `rentalIncome` and domestic `incomes` rent records are treated as
ordinary immovable-property rent of the one adult when there is exactly one
adult. For multiple adults, recipient allocation is not provided: no charge is
computed and `unsupported` explains the gap. Actual property type and
accommodation status are not supplied by these aggregate inputs; `unsupported`
records the ordinary-lease assumption. This rule is national.
-/

namespace VnGlobal.OwnerRent26
open TaxKernel TaxKernel.Global

def annualRent (g : CanonGlobal) : Int :=
  pos g.household.rentalIncome +
    isum ((g.incomes.filter fun i => i.kind == .rent && !i.foreign).map (fun i => pos i.amount))

def rentDue (revenue : Int) : Int :=
  divR .down (500 * pos (revenue - 1000000000)) BP

def amendFamily (f : Family) : Family :=
  { f with run := fun args g prior =>
      let other := (f.run args g prior).filter (fun c => !(c.isEvent .householdRent))
      let revenue := annualRent g
      if g.entity == .company || g.household.adults.length != 1 || revenue <= 1000000000 then other
      else other ++
        [charge .pit "Thuế TNCN cho thuê bất động sản (5 % phần doanh thu vượt ngưỡng)"
          revenue (fun x => pos (x - 1000000000)) (fun x => divR .down (500 * x) BP)
          (eventTag := some .householdRent)
          (statute := "Luật 109/2025/QH15 Điều 7(4), 29(2); Luật 09/2026/QH16 Điều 1, 5(2); Nghị định 68/2026/NĐ-CP Điều 4(4)(a), sửa đổi bởi Nghị định 141/2026/NĐ-CP Điều 1(1), 3: 2026 threshold VND 1 billion; 5% of excess")] }

def amend (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id == some VnGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads then amendFamily f else f,
    unsupported := fun args g => m.unsupported args g ++
      (if annualRent g > 0 && g.entity != .company then
         if g.household.adults.length == 1 then
           ["2026 rentalIncome/rent assumes a resident individual's domestic immovable-property lease, not accommodation services; specify property and recipient facts for other cases"]
         else ["2026 rental income: recipient allocation among household adults is not supplied; no individual rental charge computed"]
       else []) }

def dated : DatedModel := { MF.dated with years := MF.dated.years.map amend }

-- Statutory boundaries of the 2026 annual excess; 2025 is not wrapped.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rentDue 1000000000 == 0
#guard rentDue 1200000000 == 10000000

end VnGlobal.OwnerRent26
