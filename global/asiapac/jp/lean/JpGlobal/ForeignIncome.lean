import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# JP: foreign-source income of a resident (`incomes` records with `foreign: true`), 2025 and 2026 keys

所得税法 (e-Gov text in force 2025-07-01, `jp/law/egov/shotokuzei_2025-07-01.txt`):
* 第七条第一項第一号: 非永住者以外の居住者 is taxed on 「全ての所得」. Pay from abroad is 給与所得 with the other pay (第二十八条);
  interest and dividends received abroad without a paying agent in Japan are outside the separate withholding taxation
  of 租税特別措置法 第三条, 第八条の四 and enter 総所得金額 (第二十二条, 第八十九条), dividends without the 配当控除 of
  第九十二条 (内国法人 only).
* 第二条第一項第四号: 非永住者 = 「居住者のうち、日本の国籍を有しておらず、かつ、過去十年以内において国内に住所又は居所を有していた
  期間の合計が五年以下である個人」; 第七条第一項第二号: taxed on 「国外源泉所得…以外の所得及び国外源泉所得で国内において支払われ、
  又は国外から送金されたもの」.
* 第九十五条第一項: the 外国所得税 is credited up to the 控除限度額, the part of the year's 所得税の額 (第八十九条から第九十三条まで)
  that corresponds to the 国外所得金額; computed as that tax x foreign income / total income (the decree's proportion).

Inputs: `incomes[]` records `{kind: wages | interest | dividend, amount, person, foreign: true, withheld}` (`withheld` =
the foreign tax); for a 非永住者 `adults[].yearsResidentInLastTen` (5 or less) with a `nationality` other than JP, and on
the record `remittedAmount` (the part paid in or remitted to Japan; none stated = none). The tax is the income tax
line with the foreign amounts less the line without them (pay added to the person's pay, interest and dividends to
the aggregate income). Not applied: the 復興特別所得税 and 住民税 credits, the 第八条の四 election for listed shares, the
remittance ordering rule of the decree.
-/

namespace JpGlobal.ForeignIncome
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
  | some n => decide (n ≤ 5) && nat != "" && nat != "JP" && !(TaxKernel.K.«national».bool a false)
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
  let c1 := addToRaw cw { rentalIncome := fin }
  let o1 := m.pit args c1
  let add := jsonIncomeTax o1 - jsonIncomeTax (m.pit args c)
  let ps := persons o1
  let tax := isum (ps.map fun p => pos (TaxKernel.K.«taxBeforeCredits_sanshutsuZei».int p))
  let total := isum (ps.map fun p => pos (TaxKernel.K.«totalIncome_gokeiShotoku».int p))
  let earned := isum (ps.zipIdx.map fun (p, i) =>
    let fw := isum (((rs.filter fun r => r.kind == .wages && r.person == i)).map (·.taxable))
    let w := TaxKernel.K.«wages».int p
    if w ≤ 0 then 0 else pos (TaxKernel.K.«salaryIncome_kyuyoShotoku».int p) * (min fw w) / w)
  let finc := min total (fin + earned)
  let limit := if total ≤ 0 then 0 else tax * finc / total
  let ftax := isum (rs.map (·.tax))
  let credit := max 0 (min ftax (min limit add))
  [flatCharge .pit "所得税・住民税 (国外源泉所得: 給与所得・総合課税)" add (base := isum (rs.map (·.taxable)))
     (statute := "所得税法 第七条第一項第一号・第二号, 第二十二条, 第二十八条, 第八十九条")]
  ++ (if credit ≤ 0 then [] else
    [flatCharge .pit "外国税額控除" (-credit) (base := ftax)
       (statute := "所得税法 第九十五条第一項 (控除限度額: 所得税の額 x 国外所得金額 / 所得総額)")])

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || nonResident g || (recs g).isEmpty then [] else
  ["foreign-source income of a resident (所得税法 第七条, 第九十五条): interest and dividends received abroad are taken in 総所得金額 (no 措置法 第八条の四 election); the foreign tax credit is taken on the national income tax only; a 非永住者 (yearsResidentInLastTen 5 or less, nationality not JP) is taxed on remittedAmount only"]

def family (m : GlobalModel) : Family :=
  { name := "1100 国外源泉所得 (居住者: 所得税法 第七条, 第九十五条)", covers := [],
    run := fun args g _ => charges m args g }

def withFI (m : GlobalModel) : GlobalModel :=
  let f := family m
  let u := m.unsupported
  { m with families := m.families ++ [f], unsupported := fun args g => u args g ++ notes g }

def dated (d : DatedModel) : DatedModel := { d with base := withFI d.base, years := d.years.map withFI }

end JpGlobal.ForeignIncome
