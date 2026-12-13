import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KR: foreign-source income of a resident (`incomes` records with `foreign: true`), 2025 and 2026 keys

소득세법 (law.go.kr text in force 2026-07-01, `kr/law/lawgo/소득세법_20260701.txt`):
* 제3조 제1항: 「거주자에게는 이 법에서 규정하는 모든 소득에 대해서 과세한다. 다만, 해당 과세기간 종료일 10년 전부터 국내에 주소나
  거소를 둔 기간의 합계가 5년 이하인 외국인 거주자에게는 과세대상 소득 중 국외에서 발생한 소득의 경우 국내에서 지급되거나 국내로
  송금된 소득에 대해서만 과세한다.」
* 제14조 제3항 제6호: only interest and dividends 「제127조에 따라 원천징수된 소득」 within 2천만원 are taxed separately; foreign
  interest and dividends not withheld in Korea are in 종합소득과세표준, with the tax of 제62조 (14 % on the financial
  income up to the 종합과세기준금액, the scale above it, never less than the 제2호 amount). A foreign dividend has no
  gross-up (제17조 제3항: dividends of domestic companies), so it is stacked as financial income without it.
* 제20조: pay from abroad is 근로소득 with the other pay.
* 제57조 제1항: the 외국소득세액 is credited within the 공제한도금액 = 종합소득산출세액 x 국외원천소득 / 종합소득금액. The local
  income tax has no such credit.

Inputs: `incomes[]` records `{kind: wages | interest | dividend, amount, person, foreign: true, withheld}` (`withheld` =
the foreign tax); for the 제3조 제1항 단서 `adults[].yearsResidentInLastTen` (5 or less) with a `nationality` other than
KR, and on the record `remittedAmount` (the part paid in or remitted to Korea; none stated = none). The tax is the
income tax line with the foreign amounts less the line without them. Not applied: the 제12조 제3호 exemption of pay for
work abroad (input `wagesForWorkAbroad`), the carry-forward of 제57조 제2항.
-/

namespace KrGlobal.ForeignIncome
open TaxKernel TaxKernel.Global Lean

/-- L057 (reviewer D9 2026-12-12): the foreign income kinds this rule reads (was the record's text; other kinds are not
records of this rule, as before). -/
inductive FiKind where
  | wages | interest | dividend
  deriving Repr, DecidableEq, Inhabited, BEq

def FiKind.ofString? : String → Option FiKind
  | "wages" => some .wages | "interest" => some .interest | "dividend" => some .dividend | _ => none

structure Rec where
  person : Nat
  kind : FiKind
  amount : Int
  taxable : Int
  tax : Int

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "employment" => "wages" | "salary" => "wages" | s => s

def incomeRecs (g : CanonGlobal) : List Json :=
  let a := TaxKernel.K.«incomes».arr g.raw
  (if a.size > 0 then a else TaxKernel.K.«incomes».arr g.household.raw).toList

def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList

def yearsIn (a : Json) : Option Int :=
  match a.getObjVal? TaxKernel.K.«yearsResidentInLastTen».name with
  | .ok v => v.getInt?.toOption
  | _ => none

/-- the short-term foreign resident: five years or less in the last ten and a stated nationality other than this state -/
def shortTerm (a : Json) : Bool :=
  let nat := TaxKernel.K.«nationality».str a
  match yearsIn a with
  | some n => decide (n ≤ 5) && nat != "" && nat != "KR" && !(TaxKernel.K.«national».bool a false)
  | none => false

def nonResident (g : CanonGlobal) : Bool :=
  (adultsJ g).any fun a => !(TaxKernel.K.«resident».bool a true) || !(TaxKernel.K.«taxResident».bool a true)

def recs (g : CanonGlobal) : List Rec :=
  let as := adultsJ g
  (incomeRecs g).filterMap fun j =>
    let k := kindOf j
    let x := TaxKernel.K.«amount».int j
    if !(TaxKernel.K.«foreign».bool j false) || x ≤ 0 then none else
    (FiKind.ofString? k).bind fun kk =>
    let p := TaxKernel.K.«person».nat j
    let t := if shortTerm (as.getD p Json.null) then min x (max 0 (TaxKernel.K.«remittedAmount».int j)) else x
    let ft := max 0 (TaxKernel.K.«withheld».int j)
    some { person := p, kind := kk, amount := x, taxable := t, tax := if t == x then ft else ft * t / x }

def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

def persons (o : Json) : List Json :=
  match o.getObjVal? TaxKernel.K.«detail».name with
  | .ok d => (TaxKernel.K.«persons».arr d).toList
  | _ => []

def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || nonResident g then [] else
  let rs := (recs g).filter fun r => decide (r.taxable > 0)
  if rs.isEmpty then [] else
  let c := m.route g
  let cw := rs.foldl (fun acc r => if r.kind == .wages then addWages acc r.person r.taxable else acc) c
  let fin := isum ((rs.filter fun r => r.kind != .wages).map (·.taxable))
  let c1 := addToRaw cw { interest := fin }
  let o1 := m.pit args c1
  let add := jsonIncomeTax o1 - jsonIncomeTax (m.pit args c)
  let ps := persons o1
  let tax := isum (ps.map fun p => pos (TaxKernel.K.«calculatedTax_55_62».int p))
  let total := isum (ps.map fun p => pos (TaxKernel.K.«comprehensiveIncome».int p))
  let earned := isum (ps.zipIdx.map fun (p, i) =>
    let fw := isum (((rs.filter fun r => r.kind == .wages && r.person == i)).map (·.taxable))
    let w := TaxKernel.K.«totalWages_chongGeubyeo».int p
    if w ≤ 0 then 0 else pos (TaxKernel.K.«earnedIncome».int p) * (min fw w) / w)
  let finc := min total (fin + earned)
  let limit := if total ≤ 0 then 0 else tax * finc / total
  let ftax := isum (rs.map (·.tax))
  let credit := max 0 (min ftax (min limit add))
  [flatCharge .pit "종합소득세·지방소득세 (국외원천소득)" add (base := isum (rs.map (·.taxable)))
     (statute := "소득세법 제3조 제1항, 제14조 제3항 제6호, 제20조, 제62조")]
  ++ (if credit ≤ 0 then [] else
    [flatCharge .pit "외국납부세액공제" (-credit) (base := ftax)
       (statute := "소득세법 제57조 제1항 (공제한도금액: 종합소득산출세액 x 국외원천소득 / 종합소득금액)")])

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || nonResident g || (recs g).isEmpty then [] else
  ["foreign-source income of a resident (소득세법 제3조, 제57조): foreign interest and dividends are taken in 종합소득 under 제62조 without gross-up; the foreign tax credit is taken on the national tax only; a foreign resident of 5 years or less in the last ten (yearsResidentInLastTen, nationality not KR) is taxed on remittedAmount only"]

def family (m : GlobalModel) : Family :=
  { name := "1100 국외원천소득 (거주자: 소득세법 제3조, 제57조)", covers := [],
    run := fun args g _ => charges m args g }

def withFI (m : GlobalModel) : GlobalModel :=
  let f := family m
  let u := m.unsupported
  { m with families := m.families ++ [f], unsupported := fun args g => u args g ++ notes g }

def dated (d : DatedModel) : DatedModel := { d with base := withFI d.base, years := d.years.map withFI }

end KrGlobal.ForeignIncome
