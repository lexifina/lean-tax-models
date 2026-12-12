import TaxKernel.Global2.Property
import LbGlobal.Transfers
import R5Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Lebanon 2025 & 2026: Built property tax (ضريبة الأملاك المبنية, OECD 4100) & 2.15 property.transfers (4400)

Primary official sources:
* **Built Property Tax Law of 17/09/1962** (قانون ضريبة الأملاك المبنية تاريخ 17/9/1962), **Article 54** as replaced by
  **Budget Law No. 324 of 12/02/2024 art. 51** (OG No. 7 of 15/02/2024; held official copy
  `law/legiliban_budget324_2024_sections.html`, sha256 `fd6e7a816cefbcf1813a2bcc3789bfe5cf561dbea9d5e3a39e706faa5b527dc3`):
  "أ- تخضع لضريبة الإملاك المبنية الإيرادات الصافي السنوية التي تعود للمكلف من كل عقار على حدة، وفقا للمعدلات التالية:
  - 4% للشطر من الإيرادات الذي لا يتجاوز مليار ومايتا مليون ليرة.
  - 6% للشطر من الإيرادات الذي يزيد على مليار ومايتا مليون ليرة ولا يتجاوز ملياران وأربعماية مليون ليرة.
  - 8% للشطر من الإيرادات الذي يزيد على ملياران وأربعماية مليون ليرة ولا يتجاوز ثلاثة مليارات وستماية مليون ليرة.
  - 11% للشطر من الإيرادات الذي يزيد على ثلاثة مليارات وستماية مليون ليرة ولا يتجاوز ستة مليارات ليرة.
  - 14% للشطر من الإيرادات الذي يزيد على ستة مليارات ليرة.
  ولا تضاف أية علاوة على هذه الضريبة."
* **Article 52** as replaced by **Budget Law No. 324/2024 art. 53** (`law/legiliban_budget324_2024_sections.html`):
  "إبتداءً من إيرادات العام 2024، ينزل مبلغ 360.000.000 ليرة من الإيرادات الصافية الخاضعة للضريبة لكل وحدة سكنية يشغلها
  شخصٌ طبيعي بصفة مالك أو أحد الشركاء في الملكية أو من هو في حكم المالك" (up to two residential units per natural person).
  Note: this LBP 360 m deduction applies **only to natural persons** (`g.entity != .company`), NOT legal entities.
* **2025 & 2026 currency**: Decree 56/2025 (2025 budget, `law/legiliban_budget2025_decree56.txt`) amended only art. 31
  (lease registration stamp LBP 200,000), leaving arts. 52 & 54 unchanged; official Ministry of Finance 2026 Citizen Budget
  (`y2026/research/src/lb/vf4/cb2026.pdf`, sha256 `f82dbf57...`) confirms no change to built property tax rates or brackets
  in the 2026 Budget Law (Law No. 40 of 10/02/2026).
* **Household rental income**: In Lebanon, net rental income from built property is taxed under Built Property Tax art. 54
  (4–14 % progressive slices), not under Decree-Law 144/1959 Title I for individuals. When a household line carries
  `household.rentalIncome > 0` or `incomes` of kind `.rent` and no `property.rentalValue` is given (preventing double
  counting), this family charges art. 54 Built Property Tax on that net annual rental income.
* **Property sales via 2.15 `property.transfers`** (when `g.purchases` is empty, preventing double counting):
  DL 20/1939 arts. 1 & 3 (Law 10/2022 art. 76: base = max(price, assessedValue)); DL 148/1959 table 2 item 1 as replaced
  by Law 10/2022 art. 92 (`law/legiliban_law10_2022_art92.png`): 3 % Lebanese buyer / 5 % non-Lebanese buyer (`buyerType == "nonResident"`
  or `nationality != "national"`), OECD 4400.
**Grade A** (primary Arabic statute text read for BPT; Grade B legiliban reprint for land transfer fee).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

def bptRate : PropRate :=
  { bands := [{ upTo := 1200000000, rateNum := 4 },
              { upTo := 2400000000, rateNum := 6 },
              { upTo := 3600000000, rateNum := 8 },
              { upTo := 6000000000, rateNum := 11 },
              { rateNum := 14 }],
    rateDen := 100 }

def bptSched : Schedule :=
  Schedule.ofUpper [(1200000000, 400), (2400000000, 600), (3600000000, 800), (6000000000, 1100)] 1400

-- provenance: property (well-formedness of the parameter record)
theorem bptSched_valid : TaxKernel.Schedule.wf bptSched = true := by decide

def bptStatuteOwner : String :=
  "Built Property Tax Law of 17/09/1962 arts. 52, 54 (Budget Law 324/2024 arts. 51, 53): 4/6/8/11/14 % slices; natural-person owner-occupied deduction LBP 360 m"

def bptStatuteRented : String :=
  "Built Property Tax Law of 17/09/1962 art. 54 (Budget Law 324/2024 art. 51): 4/6/8/11/14 % progressive slices on annual net rental income"

def bptLeviesHousehold : List PropertyLevy :=
  [{ tax := "Built property tax (net rental income)", base := .rentalValue, exempt := 360000000,
     conds := [.ownerOccupied true], rate := bptRate, statute := bptStatuteOwner },
   { tax := "Built property tax (net rental income)", base := .rentalValue,
     conds := [.ownerOccupied false], rate := bptRate, statute := bptStatuteRented }]

/-- Built Property Tax Law of 17/09/1962 art. 7 (MoF PDF mof_bpt_law1962.pdf, sha256 bd65e6e2...) & MoF Decision 880/2023
art. 9 (legiliban_dec880_2023_rental.html, sha256 ab138240...): buildings owned and occupied by commercial/industrial
enterprises taxed on real profit are excluded from Built Property Tax (`ownerOccupied: true` -> 0); third-party rented
buildings (`ownerOccupied: false`) remain taxed under art. 54 without the art. 52 natural-person LBP 360 m deduction. -/
def bptLeviesCompany : List PropertyLevy :=
  [{ tax := "Built property tax (net rental income)", base := .rentalValue,
     conds := [.ownerOccupied false], rate := bptRate,
     statute := bptStatuteRented ++ " (legal entity rented property, MoF Decision 880/2023 art. 4; art. 7 excludes owner-occupied business premises)" }]

def bptName : String := "4100 ضريبة الأملاك المبنية (Built property tax)"

/-- 2.15 `property.transfers` land-registry transfer fee (only when 2.0 `g.purchases` is empty, avoiding double count). -/
def propTransferCharges (g : CanonGlobal) : List Charge :=
  if !g.purchases.isEmpty then [] else
  match readTransfers g.raw with
  | .list ts =>
    let assessed : Int := match readPropNum g.raw .assessedValue with | .num a => a | _ => 0
    ts.zipIdx.filterMap fun (t, i) =>
      let isBuyer : Bool := match TaxKernel.K.«role».readText t with
        | .absent | .text "buyer" => true
        | _ => false
      if !isBuyer then none else
      match TaxKernel.K.«price».readNum t with
      | .num p =>
        let base := max p assessed
        let nonLeb : Bool :=
          (match TaxKernel.K.«buyerType».readText t with | .text "nonResident" => true | _ => false)
          || (g.entity != .company && lbNationality g != "national")
        let rateBp : Int := if nonLeb then 500 else 300
        some (charge .transactions "رسم الفراغ (proportional transfer fee on sales)" base id
          (fun b => divR .down (rateBp * b) BP) (event := s!"property transfer {i + 1}")
          (statute := rasmFaraghStatute (!nonLeb)))
      | _ => none
  | _ => []

def builtProperty : Family :=
  { name := bptName, covers := [.propertyRecurrent, .transactions],
    run := fun a g p =>
      let propCharges :=
        if g.entity == .company then
          (propertyLevyFamily bptName bptLeviesCompany []).run a g p
        else
          (propertyLevyFamily bptName bptLeviesHousehold []).run a g p
      -- If no property.rentalValue was given, tax domestic rental income (household.rentalIncome & non-foreign incomes[.rent])
      -- under BPT Law 17/09/1962 arts. 1, 54 & Decision 880/2023 art. 4; foreign-source rent (`foreign == true`) is outside Lebanese territoriality.
      let rentalCharges :=
        if readPropNum g.raw .rentalValue != .absent then [] else
        let hhCh :=
          if g.entity == .company then [] else
          let hhRent := pos g.household.rentalIncome
          if hhRent == 0 then [] else
          [charge .propertyRecurrent "ضريبة الأملاك المبنية (إيرادات الإيجار)" hhRent id
            (fun b => bptSched.tax Rule.unitDown b) (event := "rentalIncome") (statute := bptStatuteRented)]
        let incs := if !g.incomes.isEmpty then g.incomes else
          match g.raw.getObjVal? TaxKernel.K.«incomes».name with
          | .ok (.arr arr) => arr.toList.map parseIncome
          | _ => []
        let incCh :=
          incs.zipIdx.filterMap fun (inc, i) =>
            let amt := pos inc.amount
            if amt == 0 || inc.kind != .rent || inc.foreign then none else
            some (charge .propertyRecurrent "ضريبة الأملاك المبنية (إيرادات الإيجار)" amt id
              (fun b => bptSched.tax Rule.unitDown b) (event := s!"income {i + 1} (rental)") (statute := bptStatuteRented))
        hhCh ++ incCh
      propCharges ++ rentalCharges ++ propTransferCharges g }

def builtPropertyUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    propertyLevyNotes bptLeviesCompany [] g
  else
    propertyLevyNotes bptLeviesHousehold [] g

-- Guards: Built Property Tax Law 17/09/1962 arts. 52 & 54 (Budget Law 324/2024 arts. 51 & 53)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bptSched.tax Rule.unitDown 1200000000 == 48000000
#guard bptSched.tax Rule.unitDown 2400000000 == 120000000
#guard bptSched.tax Rule.unitDown 3600000000 == 216000000
#guard bptSched.tax Rule.unitDown 6000000000 == 480000000
#guard bptSched.tax Rule.unitDown 7000000000 == 620000000
#guard bptRate.due (pos (1000000 - 360000000)) == 0
#guard bptRate.due 1000000 == 40000
-- Territoriality: foreign rental income on incomes[] yields 0; domestic rental 1.5 bn yields 66 m (1.2 bn x 4 % + 0.3 bn x 6 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (builtProperty.run [] { id := "fr", household := { id := "fr" }, incomes := [{ kind := .rent, amount := 1500000000, foreign := true }] } []).isEmpty
#guard (builtProperty.run [] { id := "dr", household := { id := "dr" }, incomes := [{ kind := .rent, amount := 1500000000, foreign := false }] } []).map (·.due) == [66000000]

end LbGlobal
