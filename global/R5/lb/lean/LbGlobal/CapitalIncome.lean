import TaxKernel.Global
import LbTax.Basic
import R5Common
import TaxKernel.Keys

/-!
# Lebanon 2025 & 2026: Title III movable capital income & individual real-estate capital gains (1100)

1. **Title III movable capital income** — Decree-Law No. 144 of 12/06/1959 arts. 69, 70, 72, 72 bis
   (held `law/legiliban_itl_art41_72.txt`, sha256 `c1268918f9e60eb8f1c98e1311d3f2c5af88ac40b012e84bfb27fa71bba585eb`):
   * **Art. 70 & 72**: 10 % flat on gross movable capital income (`حدد معدل الضريبة على دخل رؤوس الاموال المنقولة بعشرة
     بالمائة (10%) من الواردات غير الصافية`), including foreign movable capital income (art. 82).
   * **Art. 72 bis** (Law 64/2017): 10 % flat on distributions of Lebanese capital companies in all cases.
   * **Art. 69** (Decree 403/2007): 7 % flat on domestic bank deposit/account interest (`payer == "bank"` and not foreign)
     and Lebanese Treasury bill interest (`payer == "government"` and `payerResident != false` and not foreign).
2. **Individual real-estate capital gains** — DL 144/1959 **art. 45 para. 3(c)** (Law 64/2017, fetched
   `http://legiliban.ul.edu.lb/LawArticles.aspx?LawArticleID=1082889&LawID=185603`) as modified by **Budget Law No. 324
   of 12/02/2024 art. 86** (held `law/legiliban_budget324_2024_sections.html`, sha256 `fd6e7a81...`):
   * Principal residence (`kind == .home` or `mainHome == true`): exempt (`تستثنى من الضريبة المذكورة اعلاه ارباح التفرغ عن
     امكنة السكن الاساسية للشخص الطبيعي على ان لا تتجاوز المسكنين`; cap of two residences not tracked across disposals).
   * Non-residential real estate / land (`kind == .realEstate || kind == .land`, `!mainHome`):
     - 8 % reduction of the gain per full year held (`تنزل عن كل سنة كاملة تفصل بين تاريخ حيازة العقار وتاريخ التفرغ عنه،
       نسبة 8% من قيمة ربح التفرغ`), fully exempt at 12 full years or more (`ويعفى من الضريبة ربح التفرغ عن العقار اذا كان
       المتفرغ قد استمر في حيازته لمدة 12 سنة كاملة وما فوق`).
     - Statutory rate 15 %, temporarily reduced to **1 %** until **31/12/2026** by Budget Law 324/2024 art. 86
       (`خلافًا لأي نص آخر، وبصورة استثنائية، ولمدة تنتهي في 31/12/2026، يخفض إلى واحد بالمئة (1%) معدل الضريبة على أرباح
       التفرغ عن العقارات المنصوص عليه في الفقرة الأولى من البند ج من ثالثًا من المادة 45`). Applies to both 2025 and 2026.
3. **Individual domestic `incomes[]` of Title I (`.royalty`, `.services`, `.selfEmployment`) and Title II (`.wages`)**:
   * **DL 144/1959 arts. 2, 3, 4(d)** (held MoF consolidated `itl.nfkc.txt`, sha256 `2f5fe07a...`):
     - Art. 2: `تتناول الضريبة أرباح المهن والمؤسسات التجارية والصناعية والحرفية، وأرباح المهن الحرة، وربح كل عمل يدر ريعاً غير خاضع لضريبة أخرى على الدخل`.
     - Art. 3 (territoriality): `تفرض الضريبة باسم الأشخاص الحقيقيين والمعنويين، المقيمين في الأراضي اللبنانية أو في الخارج، على مجموع الأرباح التي يحققونها في لبنان`.
     - Art. 4(d): `كل شخص حقيقي أو معنوي حصل على ربح من عمل يدر ريعاً غير خاضع لضريبة أخرى على الدخل`.
   * Domestic (`!inc.foreign`) royalty, professional/other services, self-employment, and wage items carried in `g.incomes`
     are stacked onto the corresponding adult via `LbTax.out` (preserving art. 31 family deduction, art. 57 Title I/II
     interaction, and arts. 32 / 58 progressive scales). Foreign-source Title I/II incomes (`inc.foreign == true`) bear 0
     under Lebanese territoriality (art. 3 & art. 47), whereas foreign dividends & interest remain taxed at 10 % under art. 82.
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common Lean

/-- Read `incomePayers.interest.payer` and `payerResident` from the top-level JSON line. -/
def interestPayer (g : CanonGlobal) : String × Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok ip =>
    match ip.getObjVal? TaxKernel.K.«interest».name with
    | .ok obj =>
      let payer := match obj.getObjValAs? String "payer" with | .ok s => s | .error _ => ""
      let resident := match obj.getObjValAs? Bool "payerResident" with | .ok b => b | .error _ => true
      (payer, resident)
    | .error _ => ("", true)
  | .error _ => ("", true)

def interestRateBp (g : CanonGlobal) : Int :=
  let (payer, resident) := interestPayer g
  if (payer == "bank" && resident) || (payer == "government" && resident) then 700 else 1000

/-- Read per-item `payer` and `payerResident` on `incomes[i]`, falling back to `incomePayers.interest`. -/
def incomeInterestRateBp (g : CanonGlobal) (i : Nat) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .ok (.arr arr) =>
    match arr[i]? with
    | some obj =>
      let hasPayer := match obj.getObjVal? TaxKernel.K.«payer».name with | .ok (.str _) => true | _ => false
      if hasPayer then
        let payer := match obj.getObjValAs? String "payer" with | .ok s => s | .error _ => ""
        let pres := match obj.getObjValAs? Bool "payerResident" with | .ok b => b | .error _ => true
        if (payer == "bank" && pres) || (payer == "government" && pres) then 700 else 1000
      else interestRateBp g
    | none => interestRateBp g
  | _ => interestRateBp g

/-- True unless explicit `resident: false` is set on the relevant adult, household, or top-level JSON (DL 144/1959 arts. 77 & 82
tax foreign securities only for persons resident in Lebanon: "المقيمين في لبنان"). -/
def isResidentAdult (g : CanonGlobal) (person : Nat) : Bool :=
  let adultRes : Option Bool :=
    match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr arr) =>
      match arr[person]? with
      | some a => match a.getObjValAs? Bool "resident" with | .ok b => some b | .error _ => none
      | none => none
    | _ => none
  match adultRes with
  | some b => b
  | none =>
    match g.household.raw.getObjValAs? Bool "resident" with
    | .ok b => b
    | .error _ =>
      match g.raw.getObjValAs? Bool "resident" with
      | .ok b => b
      | .error _ => true

def interestStatuteFor (rateBp : Int) : String :=
  if rateBp == 700 then
    "DL 144/1959 art. 69 (Decree 403/2007: 7 % Title III tax on Lebanese bank-deposit / Treasury bill interest)"
  else
    "DL 144/1959 arts. 70, 72, 82 (10 % Title III tax on movable capital income)"

/-- Individual real-estate capital gain tax (2025 & 2026: 1 % under Law 324/2024 art. 86, 8 %/yr abatement, exempt >= 12 yrs & principal residence). -/
def hhRealEstateGainTax (d : Disposal) : Int :=
  if (d.kind != .realEstate && d.kind != .land) || d.mainHome then 0 else
  let gain := pos d.gain
  let years : Int := (d.heldMonths : Int) / 12
  if gain == 0 || years >= 12 then 0 else
  let abated := divR .down (gain * (100 - 8 * years)) 100
  divR .down (100 * abated) BP

/-- Compute the exact marginal PIT delta from domestic (`!foreign`) `incomes[]` of kind `.royalty`, `.services`,
`.selfEmployment` (Title I, arts. 2, 3, 4(d), 31-32) and `.wages` (Title II, arts. 47-58), stacked onto `g.household`
via `LbTax.out`. Foreign Title I/II items (`foreign == true`) yield 0 by territoriality (art. 3 & art. 47). -/
def domesticEarnedIncomesCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let dom := g.incomes.filter fun inc =>
    !inc.foreign && pos inc.amount > 0 &&
      (inc.kind == .royalty || inc.kind == .services || inc.kind == .selfEmployment || inc.kind == .wages)
  if dom.isEmpty then [] else
  let h0 := g.household
  let baseTax := (LbTax.out h0).incomeTax
  let addToAdult (c : HouseholdLine) (person : Nat) (isWage : Bool) (amt : Int) : HouseholdLine :=
    let idx := if person == 1 && c.adults.length >= 2 then 1 else 0
    let adults' := c.adults.zipIdx.map fun (a, i) =>
      if i == idx then
        if isWage then { a with wages := a.wages + amt } else { a with selfEmployment := a.selfEmployment + amt }
      else a
    { c with adults := adults' }
  let (h1, seSum, wSum) := dom.foldl (fun (acc : HouseholdLine × Int × Int) inc =>
    let (c, seA, wA) := acc
    let amt := pos inc.amount
    if inc.kind == .wages then (addToAdult c inc.person true amt, seA, wA + amt)
    else (addToAdult c inc.person false amt, seA + amt, wA)) (h0, 0, 0)
  let delta := pos ((LbTax.out h1).incomeTax - baseTax)
  if delta == 0 then [] else
  let totalBase := seSum + wSum
  let label :=
    if seSum > 0 && wSum == 0 then "ضريبة الباب الأول (إتاوات وخدمات ومهن حرة)"
    else if wSum > 0 && seSum == 0 then "ضريبة الباب الثاني (رواتب وأجور إضافية)"
    else "ضريبة الدخل على الإيرادات المحلية (البابان الأول والثاني)"
  let st :=
    if seSum > 0 && wSum == 0 then
      "DL 144/1959 arts. 2, 3, 4(d), 31, 32 (Budget Law 324/2024 arts. 46, 49: domestic royalties/services/self-employment on Title I scale 4-25 %; territoriality)"
    else
      "DL 144/1959 arts. 2-4, 31-32, 47-58 (Budget Law 324/2024 arts. 46-49: domestic Title I/II incomes stacked on household return)"
  [charge .pit label totalBase id (fun _ => delta) (event := "domestic incomes") (statute := st)]

def capitalIncome : Family :=
  { name := "1100 ضريبة دخل رؤوس الأموال المنقولة (الباب الثالث)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let h := g.household
      let intAmt := pos h.interest
      let divAmt := pos h.dividends
      let intCharge :=
        if intAmt == 0 then [] else
        let r := interestRateBp g
        [charge .pit "ضريبة دخل رؤوس الأموال المنقولة (فوائد)" intAmt id
          (fun b => divR .down (r * b) BP) (event := "interest") (statute := interestStatuteFor r)]
      let divCharge :=
        if divAmt == 0 then [] else
        [charge .pit "ضريبة دخل رؤوس الأموال المنقولة (توزيعات أرباح)" divAmt id
          (fun b => divR .down (1000 * b) BP) (event := "dividends")
          (statute := "DL 144/1959 art. 72 bis (Law 64/2017) & arts. 70, 72 (10 % on corporate distributions and movable capital)")]
      let incCharges :=
        g.incomes.zipIdx.filterMap fun (inc, i) =>
          let amt := pos inc.amount
          if amt == 0 then none
          else if inc.foreign && !isResidentAdult g inc.person then none
          else match inc.kind with
            | .interest =>
              let r := if inc.foreign then 1000 else incomeInterestRateBp g i
              some (charge .pit "ضريبة دخل رؤوس الأموال المنقولة (فوائد)" amt id
                (fun b => divR .down (r * b) BP) (event := s!"income {i + 1} (interest)")
                (statute := interestStatuteFor r))
            | .dividend =>
              some (charge .pit "ضريبة دخل رؤوس الأموال المنقولة (توزيعات أرباح)" amt id
                (fun b => divR .down (1000 * b) BP) (event := s!"income {i + 1} (dividend)")
                (statute := "DL 144/1959 art. 72 bis (Law 64/2017) & arts. 70, 72, 82 (10 % on distributions)"))
            | _ => none
      let dispCharges :=
        g.disposals.zipIdx.filterMap fun (d, i) =>
          let t := hhRealEstateGainTax d
          if t == 0 then none else
          some (charge .pit "ضريبة أرباح التفرغ عن العقارات (المادة 45-ج)" (pos d.gain) id (fun _ => t)
            (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "DL 144/1959 art. 45(3)(c) (Law 64/2017: 8 %/yr abatement, exempt >= 12 yrs & principal residence) & Budget Law 324/2024 art. 86 (1 % until 31/12/2026)"))
      intCharge ++ divCharge ++ incCharges ++ domesticEarnedIncomesCharges g ++ dispCharges }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (1000 * 1500000000) BP == 150000000
#guard divR .down (700 * 1500000000) BP == 105000000
-- non-residential real estate gain 1,000 m held 5 years (60 mo): 60 % x 1,000 m = 600 m x 1 % = 6 m
#guard hhRealEstateGainTax { kind := .realEstate, proceeds := 1500000000, cost := 500000000, heldMonths := 60 } == 6000000
-- held 12 years (144 mo) -> 0; principal residence (.home or mainHome := true) -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hhRealEstateGainTax { kind := .realEstate, proceeds := 1500000000, cost := 500000000, heldMonths := 144 } == 0
#guard hhRealEstateGainTax { kind := .home, proceeds := 1500000000, cost := 500000000, heldMonths := 12 } == 0
#guard hhRealEstateGainTax { kind := .realEstate, proceeds := 1500000000, cost := 500000000, heldMonths := 12, mainHome := true } == 0
-- Domestic royalty 1,450 m (no other income): Title I art. 32 on (1,450 m - 450 m = 1,000 m) -> 53.8 m; foreign royalty -> 0 (territoriality)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (domesticEarnedIncomesCharges { id := "r1", household := { id := "r1", adults := [{ age := 40, wages := 0 }] }, incomes := [{ kind := .royalty, amount := 1450000000, foreign := false }] }).map (·.due) == [53800000]
#guard (domesticEarnedIncomesCharges { id := "r2", household := { id := "r2", adults := [{ age := 40, wages := 0 }] }, incomes := [{ kind := .royalty, amount := 1450000000, foreign := true }] }).isEmpty

end LbGlobal
