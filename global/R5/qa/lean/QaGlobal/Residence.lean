import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# QA: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-QA)

The model charged no income tax on a non-resident's rent from property in Qatar; `resident: false` changed nothing.
Income Tax Law No. 24 of 2018 as amended (Al Meezan text held `R5/qa/law/law-2018-24_income_tax.txt`, read
2026-11-30):
* art. 2: "تُفرض ضريبــة سـنـويـــة على مجموع دخل المكلف الخاضع للضريبة، الناشئ عن مصادر في الدولة خلال السنة
  الضريبية السابقة."; art. 1: the activity (النشاط) includes "استغلال الأملاك المنقولة وغير المنقولة"; art. 3 (3): gross
  income from real property in the State is income arising in the State; art. 9: rate 10 %;
* art. 4 (12): exempt is "الدخل الإجمالي للأشخاص الطبيعيين القطريين المقيمين في الدولة": the exemption needs residence,
  so a non-resident's rent is taxed (whatever the nationality);
* art. 4 (2): bank interest of natural persons not carrying on a taxable activity is exempt "سواءً أكانوا مقيمين أم غير
  مقيمين فيها"; art. 4 (8): dividends paid out of taxed or exempt profits are exempt; promulgation law art. 2 (3):
  salaries and wages are outside the law. These stay untaxed, as the model has them.

Scope (anything else is computed as before): one adult stated non-resident, no self-employment, the household's
rent (aggregate or `incomes` records of kind rent paid from Qatar). Rent is taken gross: the record states no
deductible expenses (arts. 5 to 8 not applied).
-/

namespace QaGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def rentQ (g : CanonGlobal) : Int :=
  pos g.household.rentalIncome +
    isum (((incomeRecs g).toList.filter (fun j => kindOf j == "rent" && !foreignRec j)).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  g.entity == .household && nonResAdult g.household.raw &&
    TaxKernel.K.«selfEmployment».int (adult0 g.household.raw) == 0 && rentQ g > 0

def family : TaxKernel.Global.Family :=
  { name := "non-resident natural person: rent from property in Qatar (Income Tax Law 24/2018 arts. 2, 3 (3), 4 (12), 9)", covers := [],
    run := fun _ g _ =>
      if !inScope g then [] else
      let r := rentQ g
      [flatCharge .pit "الضريبة على الدخل: دخل عقارات كائنة في الدولة لشخص طبيعي غير مقيم (10 %)"
         (divR .down (1000 * r) BP) (base := r)
         (statute := "Income Tax Law 24/2018 arts. 1 (النشاط), 2, 3 (3), 4 (12) (exemption for resident Qatari individuals only), 9 (10 %)")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end QaGlobal.Residence
