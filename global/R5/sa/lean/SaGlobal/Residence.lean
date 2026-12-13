import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# SA: a non-resident adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2b-SA)

The model charges no income tax on an individual's wages, dividends, interest or rent, which is right for a resident
natural person who carries on no "النشاط" (activity: "النشاط التجاري بكل صوره أو المهني أو الحرفي أو أي نشاط آخر مشابه ،
يقصد منه تحقيق الربح", نظام ضريبة الدخل المادة الأولى; employment is not an activity, so wages stay untaxed for both).
For a non-resident the law charges withholding tax on payments from a source in the Kingdom (نظام ضريبة الدخل, held
`R5/sa/law/itl_2025.txt`; اللائحة التنفيذية, القرار الوزاري 1535 as amended to 2568 of 1440/8/12, held
`R5/sa/law/zatca/Regulations_of_Income_Tax.pdf`; read 2026-11-30):
* المادة الخامسة (أ) (2) and (6): income from immovable property in the Kingdom, and dividends paid by a resident company,
  arise from a source in the Kingdom.
* المادة الثامنة والستون (أ): "يجب على كل مقيم سواء كان مكلفا أو غير مكلف بمقتضى هذا النظام ، وعلى المنشأة الدائمة في المملكة
  لغير مقيم ، ممن يدفعون مبلغا ما لغير مقيم من مصدر في المملكة استقطاع ضريبة من المبلغ المدفوع وفقا للأسعار الآتية : 1 - إيجار
  5% ." and (6): other payments set by the regulations.
* اللائحة التنفيذية المادة الثالثة والستون (1): the non-resident is taxed by withholding from the gross amount at 5 % on
  rent, distributed dividends (أرباح موزعة) and loan returns (عوائد قروض), among others.

Scope (anything else is computed as before): one adult stated non-resident (`resident` or `taxResident` false), no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains or disposals; a record paid from abroad (`foreign`, or `payerResident: false`) is not from a source in
the Kingdom and is not charged. Dividends of companies in natural gas or oil investment (exempt under the regulation)
are not separated. Social insurance is unchanged (it follows nationality, not residence).
-/

namespace SaGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend",
   (if foreignRec (payerFacts g "interest") then 0 else pos h.interest) + sumK "interest",
   pos h.rentalIncome + sumK "rent")

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    g.disposals.isEmpty && (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

def wht (x : Int) : Int := divR .halfUp (500 * x) BP

def family : TaxKernel.Global.Family :=
  { name := "non-resident withholding tax (نظام ضريبة الدخل المادة 68؛ اللائحة التنفيذية المادة 63)", covers := [],
    run := fun _ g _ =>
      if !inScope g then [] else
      let (d, i, r) := amounts g
      (if r > 0 then [flatCharge .pit "ضريبة استقطاع على الإيجار المدفوع لغير مقيم (5%)" (wht r) (base := r)
          (statute := "نظام ضريبة الدخل المادة 68 (أ) (1)")] else []) ++
      (if d > 0 then [flatCharge .pit "ضريبة استقطاع على أرباح موزعة لغير مقيم (5%)" (wht d) (base := d)
          (statute := "نظام ضريبة الدخل المادة 5 (أ) (6)، 68 (أ) (6)؛ اللائحة التنفيذية المادة 63 (1)")] else []) ++
      (if i > 0 then [flatCharge .pit "ضريبة استقطاع على عوائد قروض مدفوعة لغير مقيم (5%)" (wht i) (base := i)
          (statute := "نظام ضريبة الدخل المادة 68 (أ) (6)؛ اللائحة التنفيذية المادة 63 (1)")] else []) }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

-- provenance: statute (ITL art. 68(a)(1) and Regulations art. 63(1): rent, dividends, loan returns paid to a non-resident 5 %)
-- arithmetic: 100000 * 5 % = 5000; 30 * 5 % = 1.5 -> 2 (half up).
#guard wht 100000 == 5000 && wht 30 == 2

end SaGlobal.Residence
