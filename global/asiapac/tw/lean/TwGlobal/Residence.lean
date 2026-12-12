import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TW: a non-resident adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2-TW)

The model computes every household as 中華民國境內居住之個人 (progressive rates, exemptions and deductions, dividends
combined or separately taxed). A 非中華民國境內居住之個人 is taxed by final withholding (law.moj.gov.tw, read
2026-11-30):
* 所得稅法 第七十三條: "非中華民國境內居住之個人 ... 在中華民國境內有第八十八條規定之各項所得者，不適用第七十一條關於結算申報之規定，其
  應納所得稅應由扣繳義務人於給付時，依規定之扣繳率扣繳之".
* 各類所得扣繳率標準 第三條: dividends "按給付額、應分配額或所得數扣取百分之二十一" (一); "薪資按給付額扣取百分之十八" (二),
  6 % where the monthly pay is at most 1.5 times the 基本工資 (二 (二)); "其餘各種利息，一律按給付額扣取百分之二十" (四 (五));
  "租金按給付額扣取百分之二十" (五).

Scope (anything else is computed as before): one adult stated non-resident, no children, monthly pay above 1.5 times
the 基本工資 (2025: 28,590; 2026: 29,500, 勞動部 announcements, not re-read here; at or below it the 6 % rate applies
and the line is left as before), wages and the household's dividends, interest and rent (aggregates or `incomes`
records of those kinds) only, no self-employment, pension, capital gains, disposals, charitable or pension
contributions; income paid from abroad (`foreign`, or `payerResident: false`) is not 中華民國來源所得 and is not
charged. The resident income tax lines (1100) the model computed are reversed in one line and the withholding added;
labour and health insurance are unchanged.
-/

namespace TwGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 && !(TaxKernel.K.«resident».bool (adult0 hh) true)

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

/-- 1.5 x the monthly 基本工資 of the year, x 12 (annual pay at or below it: the 6 % rate, out of scope). -/
def lowPayLine (y : Nat) : Int := if y ≥ 2026 then 29500 * 18 else 28590 * 18

def inScope (y : Nat) (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    TaxKernel.K.«wages».int a > lowPayLine y &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend",
   (if foreignRec (payerFacts g "interest") then 0 else pos h.interest) + sumK "interest",
   pos h.rentalIncome + sumK "rent")

def nrCharges (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, i, r) := amounts g
  [flatCharge .pit "所得稅 (非居住者) 薪資 扣繳 18 %" (w * 18 / 100) (base := w) (statute := "所得稅法 第七十三條; 各類所得扣繳率標準 第三條第一項第二款"),
   flatCharge .pit "所得稅 (非居住者) 股利 扣繳 21 %" (d * 21 / 100) (base := d) (statute := "所得稅法 第七十三條; 各類所得扣繳率標準 第三條第一項第一款"),
   flatCharge .pit "所得稅 (非居住者) 利息 扣繳 20 %" (i * 20 / 100) (base := i) (statute := "所得稅法 第七十三條; 各類所得扣繳率標準 第三條第一項第四款第五目"),
   flatCharge .pit "所得稅 (非居住者) 租金 扣繳 20 %" (r * 20 / 100) (base := r) (statute := "所得稅法 第七十三條; 各類所得扣繳率標準 第三條第一項第五款")]

def family (y : Nat) : Family :=
  { name := "非中華民國境內居住之個人 (所得稅法 第七十三條)", covers := [],
    run := fun _ g prev =>
      if y < 2025 || !inScope y g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "以居住者計算之綜合所得稅 (非居住者不適用結算申報)" (-resIT)
         (statute := "所得稅法 第七十一條, 第七十三條")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end TwGlobal.Residence
