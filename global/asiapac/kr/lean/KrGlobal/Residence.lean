import KrGlobal.Y2026.Pit
import KrGlobal.Cover
import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KR: a non-resident adult with domestic real property income (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2b-KR)

The model computes every household as 거주자. For a 비거주자 without a 국내사업장 who has 국내원천 부동산소득 (rent), the
소득세법 (text in force 2026-07-01, held `asiapac/kr/law/lawgo/소득세법_20260701.txt`, read 2026-11-30) charges otherwise:
* 제121조 제2항: "국내사업장이 있는 비거주자와 제119조제3호에 따른 국내원천 부동산소득이 있는 비거주자에 대해서는 제119조제1호부터
  제7호까지, 제8호의2 및 제10호부터 제12호까지의 소득(제156조제1항 및 제156조의3부터 제156조의6까지의 규정에 따라 원천징수되는
  소득은 제외한다)을 종합하여 과세": pay (제7호) and rent (제3호) are taxed together as for a 거주자, interest and dividends are not.
* 제122조 제1항: the 거주자 rules apply, "다만, 제51조제3항에 따른 인적공제 중 비거주자 본인 외의 자에 대한 공제와 제52조에 따른
  특별소득공제, 제59조의2에 따른 자녀세액공제 및 제59조의4에 따른 특별세액공제는 하지 아니한다": no 특별소득공제 (employee health,
  long-term care and employment insurance premiums), no 표준세액공제 or other 특별세액공제; the 기본공제 for the person, the
  제51조의3 연금보험료공제 and the 제59조 근로소득세액공제 remain.
* 제156조 제1항: interest and dividends paid to a 비거주자 not attributable to a 국내사업장 are withheld as final tax:
  "1. ... 나. 가목 외의 이자소득: 지급금액의 100분의 20  2. 제119조제2호에 따른 국내원천 배당소득: 지급금액의 100분의 20"
  (bond interest of 가목, 14 %, is not separated: the line does not say interest is bond interest).
* 지방세법 제103조의13 (특별징수) and 제92조: 개인지방소득세 is 10 % of the income tax, on the withheld tax as on the 결정세액.
* 조세특례제한법 제100조의3, 제100조의28 (근로·자녀장려금) are for 거주자 only: reversed with the resident lines.

Scope (anything else is computed as before): one adult stated non-resident (`resident` or `taxResident` false), no children, rent from Korea (not the
제12조 제2호 나목 exempt single home), wages, the household's dividends, interest and rent (aggregates or `incomes`
records of those kinds) only, no self-employment, pension, capital gains, disposals, charitable or pension
contributions. A record paid from abroad (`foreign`, or `payerResident: false`) is not 국내원천소득 and is not charged.
A non-resident without rent or a place of business (제121조 제3항, separate taxation of each income) is not changed
here. The resident income tax lines (1100, national and local) are reversed in one line and the non-resident charges
added; social insurance is unchanged.
-/

namespace KrGlobal.Residence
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

/-- Domestic-source (dividends, interest, rent): household aggregates plus `incomes` records not paid from abroad. -/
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
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j)) &&
    !KrGlobal.Cover.isSingleExemptHomeRent g && (amounts g).2.2 > 0

/-- 제121조 제2항, 제122조 제1항: the 결정세액 on pay and rent (rent as 부동산임대 사업소득, as the model's resident rent
line takes it), with the person's 기본공제 only, no 특별소득공제 (`standard := some true` leaves it out) and no
특별세액공제 (the 표준세액공제 the resident computation then gives is not deducted): 산출세액 less the 근로소득세액공제. -/
def comprehensive (y : Nat) (age : Nat) (wages rent : Int) : Int :=
  let o := KrTax26.personWith { age, wages, biz := rent, noSelfPension := true, standard := some true, year := (y : Int) } true
  pos (o.calcTax - o.dividendCredit - o.earnedCr)

def nrCharges (y : Nat) (g : CanonGlobal) : List Charge :=
  let a := adult0 g.household.raw
  let w := pos (TaxKernel.K.«wages».int a)
  let (d, i, r) := amounts g
  let det := comprehensive y (TaxKernel.K.«age».nat a 40) w r
  let wh := divR .down (2000 * i) BP + divR .down (2000 * d) BP
  [flatCharge .pit "종합소득세 (비거주자: 근로소득·국내원천 부동산소득 종합과세)" det (base := w + r)
     (statute := "소득세법 제121조 제2항, 제122조 제1항 (특별소득공제·특별세액공제 없음), 제51조, 제55조, 제59조"),
   flatCharge .pit "개인지방소득세 (비거주자 종합소득)" (det / 10) (level := .local) (base := det)
     (statute := "지방세법 제91조, 제92조"),
   flatCharge .pit "소득세 원천징수 (비거주자 이자·배당소득 20 %)" wh (base := i + d)
     (statute := "소득세법 제121조 제2항 괄호, 제156조 제1항 제1호 나목, 제2호"),
   flatCharge .pit "개인지방소득세 특별징수 (비거주자 이자·배당소득)" (wh / 10) (level := .local) (base := wh)
     (statute := "지방세법 제103조의13")]

/-- Last family: for a non-resident in scope, the resident income tax lines are reversed and the non-resident charges
added. -/
def family (y : Nat) : TaxKernel.Global.Family :=
  { name := "비거주자 (소득세법 제121조 제2항, 제122조, 제156조)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "거주자로 계산한 소득세·지방소득세 (비거주자에게 부과하지 않음)" (-resIT)
         (statute := "소득세법 제121조, 제122조; 조세특례제한법 제100조의3, 제100조의28")] ++ nrCharges y g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end KrGlobal.Residence
