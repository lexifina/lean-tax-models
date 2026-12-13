import JoTax.InterestPayer
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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

namespace JoGlobal.InterestPayer
open TaxKernel TaxKernel.Global Lean

def recordFacts (g : CanonGlobal) (i : Nat) : Json :=
  ((TaxKernel.K.«incomes».arr g.raw).toList).getD i Json.null

def validPerson (g : CanonGlobal) (r : Income) (facts : Json) : Bool :=
  r.person < g.household.adults.length &&
    match facts.getObjVal? TaxKernel.K.«person».name with
    | .error _ | .ok Json.null => true
    | .ok (.num n) =>
        let denominator : Int := (10 : Int) ^ n.exponent
        n.mantissa >= 0 && n.mantissa % denominator == 0
    | _ => false

def recordTreatment (g : CanonGlobal) (r : Income) (i : Nat) : JoTax.InterestPayer.Treatment :=
  let facts := recordFacts g i
  let t := JoTax.InterestPayer.treatment facts r.amount ((g.household.bool? "resident").getD true)
  if t == .ordinary && (!validPerson g r facts || r.withheld != 0) then .uncomputed else t

/-- Internal PIT assessment mapping; the original global household, income receipts and SSC wage inputs remain intact. -/
def addOrdinary (c : HouseholdLine) (i : Nat) (amount : Int) : HouseholdLine :=
  if amount == 0 then c else
  { c with
    adults := c.adults.zipIdx.map (fun (a, k) =>
      if k == i then { a with selfEmployment := a.selfEmployment + amount } else a),
    raw := let adults := TaxKernel.K.«adults».arr c.raw
           if i < adults.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (adults.modify i fun a =>
             a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + amount)))) else c.raw }

def aggregateInput (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  { c with
    raw := c.raw.setObjVal! TaxKernel.K.«incomePayers».name
      (match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with | .ok o => o | _ => Json.null) }

def route (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.companyOnly then c else
  let input := aggregateInput g c
  let (first, second) := JoTax.InterestPayer.ordinaryShares input
  let base := { c with interest := JoTax.InterestPayer.finalAmount input,
                       raw := c.raw.setObjVal! TaxKernel.K.«incomePayers».name Json.null }
  let base := addOrdinary (addOrdinary base 0 first) 1 second
  let c := g.incomes.zipIdx.foldl (fun acc (r, i) =>
    if r.kind != .interest || r.foreign then acc else
    match recordTreatment g r i with
    | .bank => { acc with interest := acc.interest + r.amount }
    | .ordinary => addOrdinary acc r.person r.amount
    | .uncomputed => acc) base
  let rents := isum ((g.incomes.filter (fun r => r.kind == .rent && !r.foreign)).map (·.amount))
  { c with rentalIncome := c.rentalIncome + rents,
           raw := (c.raw.setObjVal! TaxKernel.K.«interest».name (toJson c.interest)).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + rents)) }

def notes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  JoTax.InterestPayer.notes (aggregateInput g g.household) ++
    g.incomes.zipIdx.filterMap (fun (r, i) =>
      if r.kind == .interest && !r.foreign && r.amount != 0 && recordTreatment g r i == .uncomputed then
        some s!"Interest income record {i + 1}: payer/source/recipient, person or withholding/negative-income class not represented by Income Tax Law34/2014 arts3(a),12(a)(2),(c); tax on this record not computed (2025/2026)."
      else none)

end JoGlobal.InterestPayer
