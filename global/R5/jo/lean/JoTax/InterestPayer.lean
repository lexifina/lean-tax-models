import TaxKernel
import TaxKernel.Keys

/-!
Jordan owner ownjo: domestic natural-person interest by the actual payer class, both2025/2026.
Income Tax Law34/2014 amended38/2018 arts3(a),(15),9(a),11(a),(e),(f),12(a)(2),(c).
«والمدفوع لأي شخص من البنوك والشركات المالية في المملكة بنسبة (5%) للشخص الطبيعي».
«لا يدخل في الدخل الإجمالي للمكلف الدخل الخاضع للاقتطاع من المصدر في حال كان المبلغ المقتطع ضريبة قطعية».
Domestic private-loan interest paid by an individual does not satisfy that bank/financial-company finality class;
the ordinary natural-person scale applies, with the year's existing exemptions and contribution computation.
Official https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل; held2026-11-20/footer2026-11-16.
Arabic page1 SHA087138529bea8edacb2d02ab109f2477a4d7129717be57c748d03e685f92eac4,
page2 SHAeb3dbb380f23c32b7f399ce8c66971fc2f1230363b058df90a8f2a6010799d3c.
No indexed figure changed. Existing payer/source/person facts determine the class; no confirmation/election input.
Unlabelled household interest retains the pre-existing deposit-head convention; it is not a general finality rule
for unidentified private-loan income. Explicit company/fund/government/other or unreadable payer classes,
nonresident individual recipients and negative individual-payer amounts are uncomputed, with a notice.
Aggregate ownership retains the existing equal couple split; direct records use their stated adult.
-/

namespace JoTax.InterestPayer
open TaxKernel Lean

inductive Treatment where
  | bank | ordinary | uncomputed
  deriving BEq, Inhabited

def aggregateFacts (j : Json) : Json :=
  match j.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? TaxKernel.K.«interest».name with | .ok f => f | _ => Json.null)
  | _ => Json.null

def treatment (facts : Json) (amount : Int) (resident : Bool) : Treatment :=
  let p := match facts.getObjVal? TaxKernel.K.«payer».name with
    | .ok Json.null => ""
    | .ok (.str s) => if s.isEmpty then "unreadable" else s
    | .error _ => ""
    | _ => "unreadable"
  if p == "" then .bank else
  if p == "bank" then
    match facts.getObjVal? TaxKernel.K.«payerResident».name with
    | .ok (.bool false) => .uncomputed
    | .ok (.bool true) | .ok Json.null | .error _ => .bank
    | _ => .uncomputed
  else if p == "individual" && amount > 0 && resident then .ordinary else .uncomputed

def ofCanon (c : HouseholdLine) : Treatment :=
  treatment (aggregateFacts c.raw) c.interest ((c.bool? "resident").getD true)

def ordinaryShares (c : HouseholdLine) : Int × Int :=
  if ofCanon c != .ordinary then (0, 0) else
  if c.isCouple then (half1 c.interest, half2 c.interest) else (c.interest, 0)

def finalAmount (c : HouseholdLine) : Int := if ofCanon c == .bank then c.interest else 0

def notes (c : HouseholdLine) : List String :=
  if c.interest == 0 || ofCanon c != .uncomputed then [] else
  ["Interest aggregate: payer/source/recipient or signed-income class not represented by Income Tax Law34/2014 arts3(a),12(a)(2),(c); tax on this interest not computed (2025/2026)."]

end JoTax.InterestPayer
