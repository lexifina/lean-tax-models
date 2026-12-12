import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# JP: a non-resident adult (`household.adults[0].resident = false`), tax years from 2025 (G-gfr2-JP)

The model computes every household as a 居住者. For a 非居住者 without a permanent establishment the 所得税法 (text in
force 2026-11-27, e-Gov `340AC0000000033`) and 地方税法 (`325AC0000000226`) charge otherwise:
* 所得税法 第百六十四条第二項第二号: 恒久的施設を有しない非居住者 has the 国内源泉所得 of 第百六十一条第一項第八号から第十六号まで
  (interest 8, dividends 9, pay for services in Japan 12 イ) taxed under 第三節 (分離課税); 第百六十九条: "他の所得と区分して所得税を
  課するものとし、その所得税の課税標準は、その支払を受けるべき当該国内源泉所得の金額"; 第百七十条: "百分の二十（当該国内源泉所得の
  金額のうち第百六十一条第一項第八号及び第十五号（国内源泉所得）に掲げる国内源泉所得に係るものについては、百分の十五）": pay 20 %,
  dividends 20 %, interest 15 %, no employment income deduction and no personal deductions.
* 第百六十四条第一項第二号: real-property rent (第百六十一条第一項第七号) is taxed under 総合課税; 第百六十五条 computes it as for
  a resident, without 第七十三条から第七十七条まで and 第七十九条から第八十五条まで: the 第八十九条 scale on the rent less the
  第八十六条 基礎控除 (58万円 up to 合計所得金額 2,350万円, then 48 / 32 / 16万円, none above 2,500万円). The 租税特別措置法
  第四十一条の十六の二 additions for low incomes are not applied (text not held).
* 復興特別所得税: 2.1 % of the income tax, as the model charges residents.
* 地方税法 第二十四条第一項第一号, 第二百九十四条第一項第一号: 所得割 and 均等割 only for an individual "住所を有する" in the
  prefecture or municipality; 第二十四条第一項第六号: 配当割 likewise; 第二十五条の二: "所得税法第二条第一項第五号に規定する非居住者が
  支払を受ける利子等については、利子割を課することができない。" No local tax is charged.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; a record paid from abroad (`foreign`, or
`payerResident: false`) is not 国内源泉所得 and is not charged. The resident income tax lines (1100, national and local)
the model computed are reversed in one line and the non-resident charges added; social insurance is unchanged.
Dividends are charged at the 第百七十条 20 % (the 租税特別措置法 第九条の三 15 % for listed shares is not applied: text
not held, and the line does not say the shares are listed).
-/

namespace JpGlobal.Residence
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

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

/-- Domestic-source (dividends, interest, rent): household aggregates plus `incomes` records not paid from abroad. -/
def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend",
   (if foreignRec (payerFacts g "interest") then 0 else pos h.interest) + sumK "interest",
   pos h.rentalIncome + sumK "rent")

/-- 所得税法 第八十六条第一項 (from 2025): the 基礎控除 by 合計所得金額. For tax years from 2026 第一号 reads "六十二万円"
(e-Gov revision 340AC0000000033_20261201, `law/egov/shotokuzei_2026-12-11.txt`; A5 law fix 11 Dec 2026: the 2026 key
used the 2025 五十八万円); the 措置法第41条の16の2 addition is for 居住者 only. -/
def basic (total : Int) (y : Nat := 2025) : Int :=
  if total ≤ 23500000 then (if y ≥ 2026 then 620000 else 580000) else if total ≤ 24000000 then 480000
  else if total ≤ 24500000 then 320000 else if total ≤ 25000000 then 160000 else 0

/-- 所得税法 第八十九条第一項 on 課税総所得金額 (cut to 1,000 yen, 国税通則法 第百十八条第一項). -/
def scale (ti0 : Int) : Int :=
  let ti := (pos ti0) / 1000 * 1000
  if ti ≤ 1950000 then ti * 5 / 100
  else if ti ≤ 3300000 then ti * 10 / 100 - 97500
  else if ti ≤ 6950000 then ti * 20 / 100 - 427500
  else if ti ≤ 9000000 then ti * 23 / 100 - 636000
  else if ti ≤ 18000000 then ti * 33 / 100 - 1536000
  else if ti ≤ 40000000 then ti * 40 / 100 - 2796000
  else ti * 45 / 100 - 4796000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scale 1140608 = 57000 ∧ scale 2000000 = 102500 ∧ basic 1140608 = 580000

def nrCharges (g : CanonGlobal) (y : Nat := 2025) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, i, r) := amounts g
  let tw := w * 20 / 100
  let td := d * 20 / 100
  let ti := i * 15 / 100
  let tr := scale (r - basic r y)
  let base := tw + td + ti + tr
  [flatCharge .pit "所得税 (非居住者, 給与等 20 %: 分離課税)" tw (base := w)
     (statute := "所得税法 第百六十一条第一項第十二号イ, 第百六十四条第二項第二号, 第百六十九条, 第百七十条"),
   flatCharge .pit "所得税 (非居住者, 配当等 20 %, 利子等 15 %: 分離課税)" (td + ti) (base := d + i)
     (statute := "所得税法 第百六十一条第一項第八号・第九号, 第百六十四条第二項第二号, 第百六十九条, 第百七十条"),
   flatCharge .pit "所得税 (非居住者, 不動産の賃貸料: 総合課税)" tr (base := r)
     (statute := "所得税法 第百六十一条第一項第七号, 第百六十四条第一項第二号, 第百六十五条, 第八十六条, 第八十九条"),
   flatCharge .pit "復興特別所得税 (非居住者, 2.1 %)" (base * 21 / 1000) (base := base)
     (statute := "東日本大震災からの復興のための施策を実施するために必要な財源の確保に関する特別措置法 第十三条")]

def family (y : Nat) : Family :=
  { name := "非居住者 (所得税法 第百六十四条; 地方税法 第二十四条, 第二十五条の二, 第二百九十四条)", covers := [],
    run := fun _ g prev =>
      if y < 2025 || !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "居住者として計算した所得税・住民税 (非居住者には課されない)" (-resIT)
         (statute := "所得税法 第百六十四条; 地方税法 第二十四条第一項, 第二十五条の二, 第二百九十四条第一項")] ++ nrCharges g y }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end JpGlobal.Residence
