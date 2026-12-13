import KrGlobal.Sub
import KrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# South Korea 2025: value added tax (5111), tobacco consumption tax and its local education tax (5121)

Sources: law.go.kr (국가법령정보센터) texts saved in `kr/law/lawgo/` (sha256 in `SHA256SUMS`). The site served the
current versions (부가가치세법 시행 2026-01-02, 지방세법 시행 2026-07-01); the articles used carry their amendment notes:
* **부가가치세법 제30조**: "부가가치세의 세율은 10퍼센트로 한다" (unchanged since the 2013 recodification).
* **제26조 ①** (<개정 … 2024. 12. 31.>, so the 2025 wording): exempt 1. unprocessed food, 2. tap water, 5. medical and
  health services, 6. education services, 7. passenger transport (air, express and chartered buses, taxis, high-speed
  rail excepted), 8. books, newspapers, magazines, 11. financial and insurance services, 12. letting of housing.
* **지방세법 제52조 ① 1. 가.** 담배소비세 "제1종 궐련: 20개비당 1,007원"; **제151조 ① 4.** 지방교육세 "담배소비세액의
  1만분의 4,399".
Session 10: the 지방세법 version in force from 2025-01-01 (law.go.kr lsiSeq 268065, Law No. 20630,
`kr/law/lawgo/지방세법_20250101_268065.txt`, found through the site's version list) has the same art. 52 (1) 1. 가.
(<개정 … 2017. 12. 26.>) and art. 151 (1) 4.; art. 52 (1) is next amended by Law No. 21308 of 2025-12-31, from 2026.

**Vehicle taxes (5200, session 7, grade A; kernel `VehicleTax`)**: 지방세법 (law.go.kr):
* **art. 127 (1) 1** 자동차세 on passenger cars (비영업용): displacement × won per cc by band: up to 1,000 cc 80; up to
  1,600 cc 140; above 1,600 cc 200 (the rate of the band applies to the whole displacement); **(1) 2**: non-commercial
  cars aged 3 years or more: each half-year amount = A/2 - (A/2 × 5/100)(n - 2), n = 차령 (2 ≤ n ≤ 12, older counted as
  12), so the year's tax is A × (1 - 0.05 (n - 2)); **(1) 3** other passenger cars (no displacement: electric, hydrogen)
  100,000 won (비영업용); **(3)**: a local government may set up to 50 % more by ordinance (standard rates applied).
* **arts. 150, 151 (1) 7** 지방교육세: 30 % of the 자동차세 payable.
* 차령 is defined by the Enforcement Decree of the Local Tax Act (지방세법 시행령) (not read): taken as the tax year less the year of first registration plus 1.
* Art. 130 / 128 (5): part-year ownership by days; modelled by months held (kernel `months`).
-/

namespace KrGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "부가가치세", standard := 1000,
    classOf := fun gd => match gd with
      | .food | .water | .health | .education | .transport | .books | .newspapers | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "부가가치세법 제30조 (10퍼센트), 제26조 ①"

def tobacco (xs : List Spend) : List Charge :=
  (xs.filter (·.good == .cigarettes)).flatMap fun s =>
    let dambae := divR .down (s.quantity * 1007) (20 * 1000)
    [charge .excise "담배소비세" s.quantity id (fun _ => dambae) (event := "cigarettes") (level := .local) (bearer := .consumer)
       (statute := "지방세법 제52조 ① 1. 가. (20개비당 1,007원)"),
     charge .excise "지방교육세 (담배소비세분)" dambae id (fun x => divR .down (x * 4399) BP) (event := "cigarettes")
       (level := .local) (bearer := .consumer) (statute := "지방세법 제151조 ① 4. (담배소비세액의 1만분의 4,399)")]

/-- Ordinary 2025 releases: Liquor Tax Act 7 and 8 (2025-01-01 text),
https://www.law.go.kr/법령/주세법 . Article 8(1)(2)(c) draught beer requires a
separate extracting apparatus (explicit sub=draught), container at least 8L;
80% of 885700 per kL, discarding less than 100 won per kL, through 2026.
For wine/spirits, exFactoryValue asserts Article 7 taxable domestic release value,
including taxable packaging and excluding liquor tax. Imports need a different base.
Traditional-producer eligibility, approved unpaid transfers and exemptions need facts
beyond an ordinary basket (Articles 8(3), 17, 20); they are not inferred here. -/
def liquorDuty (s : Spend) (x : SpendX) (v : LineValueX) : Option Int :=
  if s.abvBp < 100 then none else
  if s.good == .beer then
    let rate := if KrGlobal.KrSub.ofText x.sub == KrGlobal.KrSub.«draught» && v.containerMl ≥ 8000 then 708500 else 885700
    some (divR .down (pos s.quantity * rate) 1000000)
  else if !x.imported && v.exFactoryValue ≥ 0 && (s.good == .wine || s.good == .spirits) then
    some (divR .down (v.exFactoryValue * (if s.good == .wine then 30 else 72)) 100)
  else none

/-- Education Tax Act 5(1), table row 4: 10% of wine liquor tax; 30% of beer
and distilled liquor tax. Historical text and accessible table alt-text:
https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=268665&efYd=20250722
Article 5 liquor wording last amended in 2022; same rule on 2025-07-01. -/
def liquorCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  (consumptionV g).flatMap fun (s, x, _, v) =>
    match liquorDuty s x v with
    | none => []
    | some duty =>
      [charge .excise "주세" (if s.good == .beer then s.quantity else v.exFactoryValue) id
         (fun _ => duty) (event := s.good.name) (bearer := .consumer)
         (statute := "주세법 제7조, 제8조(1)2나/다,3; https://www.law.go.kr/법령/주세법"),
       charge .excise "교육세 (주세분)" duty id
         (fun d => divR .down (d * (if s.good == .wine then 10 else 30)) 100)
         (event := s.good.name) (bearer := .consumer)
         (statute := "교육세법 제5조(1) 표4; https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=268665&efYd=20250722")]

/-- 지방세법 art. 127 (1) 2: 차령 n = age + 1; factor 1 - 0.05 (n - 2) for 3 ≤ n ≤ 12 (age 2 .. 11), 50 % from n = 12. -/
def krAge : List (Int × Int) := [(2, 9500), (3, 9000), (4, 8500), (5, 8000), (6, 7500), (7, 7000), (8, 6500), (9, 6000), (10, 5500), (11, 5000)]

/-- 지방세법 제127조 제1항 제1호·제2호, 제128조 제1항 (각 기분세액 1기분·2기분 합산; 2025 lsiSeq 268065, 2026 2026-07-01) 및
    국고금 관리법 제47조 제1항·제3항 (10원 미만 끝수 절사; 2025 lsiSeq 218677, 2026 lsiSeq 276079):
    each semi-annual installment truncates below 10 won, so 2 × floor((annual / 2) / 10) × 10 = floor(annual / 20) × 20 (`Rule.downTo 20`).
    Both 2025 and Y2026 (`KrGlobal/Y2026/Other.lean`) share `krVehicleTaxes`. -/
def krCcTax (nm st : String) (mult : Int) : List VehicleTax :=
  [(0, 1000, 80), (1000, 1600, 140), (1600, VehicleTax.noBound, 200)].map fun (lo, hi, r) =>
    { name := nm, kinds := [.car], when := [(.engineCcm, lo, hi)], parts := [(.engineCcm, QtyTable.perUnit r 1)],
      ageFactors := krAge, multiplierBp := mult, round := Rule.downTo 20, level := .local, statute := st }

def krEvTax (nm st : String) (mult : Int) : VehicleTax :=
  { name := nm, kinds := [.car], fuels := [.electric, .hydrogen], fixed := 100000, multiplierBp := mult,
    round := Rule.downTo 20, level := .local, statute := st }

def krVehicleTaxes : List VehicleTax :=
  krCcTax "자동차세 (비영업용 승용자동차)" "지방세법 제127조 제1항 제1호, 제2호, 제128조 제1항 (배기량 시시당 세액, 차령 경감, 각 기분 10원 미만 절사; 국고금 관리법 제47조)" 10000
  ++ [krEvTax "자동차세 (그 밖의 승용자동차)" "지방세법 제127조 제1항 제3호 (비영업용 100,000원)" 10000]
  ++ krCcTax "지방교육세 (자동차세분)" "지방세법 제150조, 제151조 제1항 제7호 (자동차세액의 100분의 30, 각 기분 10원 미만 절사; 국고금 관리법 제47조)" 3000
  ++ [krEvTax "지방교육세 (자동차세분)" "지방세법 제150조, 제151조 제1항 제7호 (자동차세액의 100분의 30)" 3000]

/-- Historical 2025 VATAct26/30 and Decree35/36/37/38/41, URLs below.
Medical: licensed doctor services excluding all listed cosmetic exceptions.
Teaching: authorised/registered instruction excluding driving and dance academies.
Citybus excludes the decree's premium/intercity/charter/tourist categories.
Residential rent is permanent nonbusiness residence of the building only: no
land, mixed-use allocation or commercial lodging is asserted. Processed food
explicitly excludes every listed exemption. Ordinary domestic supplies only;
input credits, imports/exports and individual simplified status need other facts.
The legacy coarse route is retained when no explicit KR scope is selected. -/
def krDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def krLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def krRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "krOrdinaryDomestic" | .food, "krProcessedNonExemptFood"
  | .education, "krDrivingSchool" | .education, "krDanceAcademy"
  | .health, "krCosmeticExcludedTreatment" | .transport, "krDomesticTaxi"
  | .transport, "krDomesticHighSpeedRail" | .newspapers, "krNewspaperAdvertising"
  | .rent, "krCommercialBuilding" => some 1000
  | .water, "krTapWater" | .education, "krLicensedTeaching"
  | .health, "krLicensedMedicalNonCosmetic" | .transport, "krOrdinaryCityBus"
  | .books, "krPrintedBook" | .rent, "krPermanentResidentialBuildingOnly" => some 0
  | _, _ => none

def krDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !krDate date || value < 0 then none else
  do
    let bp ← krRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def krScopedStatute : String := "부가가치세법 제26조/제30조; 시행령 제35조-제38조/제41조; qualified2025domesticVAT; https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=269797&efYd=20250701 ; https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq=269547&efYd=20250701"

def krBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => KrGlobal.KrScope.ofText x.sub == .scoped

def krBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    krDue s.good line (krLineDate line g) s.amount true

def krBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && krDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (krBasketAmounts g).all (·.isSome)

def krBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !krBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !krBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((krBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := krScopedStatute)]

def krRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def krBusinessActive (g : CanonGlobal) : Bool := (krRegime g).startsWith "kr"

def krBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    krDue s.good line (krLineDate line g) s.net false

def krBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && krDate (TaxKernel.K.«date».str g.raw) && krRegime g == "krOrdinary2025"
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (krBusinessAmounts g).all (·.isSome)

def krBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !krBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !krBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((krBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := krScopedStatute)]

/-- Individual simplified VAT regime (간이과세자): 부가가치세법 제61조·제62조·제63조·제69조,
    시행령 제109조 제1항 (1억4백만원 미만), 제111조 제2항 (업종별 부가가치율: 소매업·음식점업 15%,
    소화물 전문 운송업 20%, 숙박업 25%, 운수업(소화물 제외) 30%; 세율 10% 적용; 4,800만원 미만 납부의무 면제).
    Both 2025 (lsiSeq 269797 / 269547, efYd 2025-07-01) and 2026 (lsiSeq 283641, efYd 2026-04-01) unchanged. -/
def krDateYear (yr : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == toString yr && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def krSimplifiedEffBp (sector : String) : Option Int :=
  match sector with
  | "retail" | "restaurant" => some 150          -- 시행령 제111조 제2항 제1호: 부가가치율 15% × 10%
  | "smallParcelDelivery" => some 200            -- 시행령 제111조 제2항 제2호: 부가가치율 20% × 10%
  | "accommodation" => some 250                  -- 시행령 제111조 제2항 제3호: 부가가치율 25% × 10%
  | "ordinaryFreight" => some 300                -- 시행령 제111조 제2항 제4호: 부가가치율 30% × 10%
  | _ => none

def krSimplifiedDue (sector : String) (grossReceipts : Int) : Option Int :=
  if grossReceipts < 0 then none else
  do
    let effBp ← krSimplifiedEffBp sector
    if grossReceipts < 48000000 then some 0      -- 부가가치세법 제69조 제1항: 4천800만원 미만 납부의무 면제
    else some (divR .down (grossReceipts * effBp) BP)  -- 부가가치세법 제63조 제2항: 공급대가 × 부가가치율 × 10%

def krSimplifiedActive (g : CanonGlobal) : Bool :=
  let vb := g.raw.getObjValD TaxKernel.K.«vatBusiness».name
  let reg := TaxKernel.K.«regime».str vb
  reg == "krSimplified2025" || reg == "krSimplified2026"

def krSimplifiedSector (g : CanonGlobal) : String :=
  let vb := g.raw.getObjValD TaxKernel.K.«vatBusiness».name
  let s1 := TaxKernel.K.«sector».str vb
  if !s1.isEmpty then s1 else
  let s2 := TaxKernel.K.«activityKind».str vb
  if !s2.isEmpty then s2 else
  let hh := g.raw.getObjValD TaxKernel.K.«household».name
  let a0 := (TaxKernel.K.«adults».arr hh).toList.getD 0 Lean.Json.null
  let s3 := TaxKernel.K.«activityKind».str a0
  if !s3.isEmpty then s3 else TaxKernel.K.«activityKind».str g.raw

def krSimplifiedReady (g : CanonGlobal) : Bool :=
  let vb := g.raw.getObjValD TaxKernel.K.«vatBusiness».name
  let reg := TaxKernel.K.«regime».str vb
  let yrOk := (g.year == 2025 && reg == "krSimplified2025" && TaxKernel.K.«sameStatusFull2025».bool vb)
           || (g.year == 2026 && reg == "krSimplified2026" && TaxKernel.K.«sameStatusFull2026».bool vb)
  let gross := TaxKernel.K.«grossReceipts».int vb (-1)
  let prior1 := TaxKernel.K.«priorCalendarGross».int vb (-1)
  let prior2 := TaxKernel.K.«secondPriorCalendarGross».int vb (-1)
  g.entity == .household
  && yrOk
  && krDateYear g.year (TaxKernel.K.«date».str g.raw)
  && gross >= 0
  && prior1 >= 0 && prior1 < 104000000           -- 시행령 제109조 제1항: 직전 연도 공급대가 1억4백만원 미만
  && prior2 >= 0 && prior2 < 104000000           -- 법 제62조 제1항: 1~6월 적용기간 기준 전전연도 1억4백만원 미만
  && TaxKernel.K.«individualEntrepreneur».bool vb       -- 법 제61조 제1항: 개인사업자
  && TaxKernel.K.«singleDomesticBusiness».bool vb       -- 법 제61조 제1항 제1호·제4호
  && TaxKernel.K.«eligibleNonExcluded».bool vb          -- 법 제61조 제1항 제2호·제3호, 시행령 제109조 제2항
  && TaxKernel.K.«continuousFullThreeYears».bool vb     -- 법 제61조 제2항·제62조 제1항: 계속사업
  && TaxKernel.K.«noElectionRestriction».bool vb        -- 법 제70조: 간이과세 포기 제한 없음
  && TaxKernel.K.«noInventoryAdjustment».bool vb        -- 법 제64조: 재고납부세액 없음
  && TaxKernel.K.«noCreditsOrInputs».bool vb            -- 법 제63조 제3항·제4항, 제46조 제1항: 공제 없음
  && TaxKernel.K.«allReceiptsTaxableDomestic».bool vb   -- 법 제63조 제1항: 전액 국내 과세 공급대가
  && TaxKernel.K.«noCorrectedAssessment».bool vb        -- 법 제63조 제7항: 결정·경정 없음
  && (krSimplifiedDue (krSimplifiedSector g) gross).isSome

def krSimplifiedStatute (yr : Nat) : String :=
  if yr == 2026 then
    "부가가치세법 제61조·제62조·제63조·제69조; 시행령 제109조 제1항(1억4백만원)·제111조 제2항(업종별 부가가치율); lsiSeq=283641 efYd=20260401"
  else
    "부가가치세법 제61조·제62조·제63조·제69조; 시행령 제109조 제1항(1억4백만원)·제111조 제2항(업종별 부가가치율); lsiSeq=269797/269547 efYd=20250701"

def krSimplified (g : CanonGlobal) : List Charge :=
  if !krSimplifiedActive g || !krSimplifiedReady g then [] else
  let vb := g.raw.getObjValD TaxKernel.K.«vatBusiness».name
  let gross := TaxKernel.K.«grossReceipts».int vb 0
  let due := (krSimplifiedDue (krSimplifiedSector g) gross).getD 0
  [charge .vat vat.name gross id (fun _ => due)
    (event := "simplified supplies") (bearer := .entity) (statute := krSimplifiedStatute g.year)]

def families : List Family :=
  [{ name := "5111 부가가치세, 5121 담배소비세·지방교육세", covers := [.vat, .excise, .useOfGoods],
     run := fun _ g _ =>
       krBasket g
       ++ krBusiness g
       ++ krSimplified g
       ++ tobacco g.consumption
       ++ liquorCharges g
       ++ vehicleTaxCharges krVehicleTaxes g }]

def absent : List Absent :=
  []

def notes : List String := ["KR 5111/5121: law.go.kr texts (부가가치세법 current version with amendment notes; 지방세법 2025 version)", "KR 5200: 지방세법 art. 127 (자동차세) and art. 151 (1) 7 (지방교육세) via kernel VehicleTax"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if krBasketActive g && !g.consumption.isEmpty && !krBasketReady g then
    ["5111 grade C: explicit2025qualifieddomesticproducts and validdate required; imports and unknown/mixed facts unpriced"] else []) ++
  (if krBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !krBusinessReady g then
    ["5111 grade C: explicit2025ordinaryregistered domestic status and qualifiedsupplies required; inputs,exports,unknownstatus and invaliddates unpriced"] else []) ++
  (if !krBasketActive g && g.consumption.any (fun s => s.good == .food) then ["food taken as unprocessed (exempt, 부가가치세법 제26조 ① 1.); processed food is taxable at 10 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["개별소비세 on cigarettes (개별소비세법 별표) and 국민건강증진부담금 not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["교통·에너지·환경세 (statutory 475 / 340 won per litre, flexible rates by decree with 2025 temporary cuts), 주행분 자동차세 and 교육세 not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["주세/교육세: ordinary2025 beer by quantity; wine/spirits require explicit domestic exFactoryValue (Article7 taxable release value). Import value, traditional producer relief (Article8(3)), approved unpaid transfers (Article17) and exemptions (Article20) require additional facts and are not modelled; draught sub asserts separate extracting apparatus with containerMl>=8000."] else [])
  ++ vehicleTaxUnknown "자동차세" krVehicleTaxes g
  ++ vehicleTaxUnmatched "자동차세" krVehicleTaxes g
  ++ (if g.vehicles.isEmpty then [] else ["자동차세 at the standard rates of 지방세법 art. 127 for non-commercial passenger cars (ordinance surcharge up to 50 % not read; commercial vehicles, vans, trucks not distinguished); 차령 taken as year - first registration + 1 (Enforcement Decree not read); 취득세 on vehicle acquisition not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11000 } == 1000
#guard vat.embedded { good := .rent, amount := 11000 } == 0
#guard (tobacco [{ good := .cigarettes, amount := 4500, quantity := 20000 }]).map (·.due) == [1007, 442]
#guard krVehicleTaxes.length == 8
#guard (krAge.map (·.2)).getLast? == some 5000
#guard (let v : Vehicle := { kind := "car", fuel := .petrol, firstRegYear := 2017, engineCcm := 1089 }
        (krVehicleTaxes.filter (·.computes 2025 v)).map (·.amount 2025 v)) == [99080, 29720]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let v : Vehicle := { kind := "car", fuel := .petrol, firstRegYear := 2018, engineCcm := 1089 }
        (krVehicleTaxes.filter (·.computes 2026 v)).map (·.amount 2026 v)) == [99080, 29720]
#guard krSimplifiedDue "retail" 47999999 == some 0
#guard krSimplifiedDue "retail" 48000000 == some 720000
#guard krSimplifiedDue "retail" 103999999 == some 1559999
#guard krSimplifiedDue "smallParcelDelivery" 103999999 == some 2079999
#guard krSimplifiedDue "accommodation" 103999999 == some 2599999
#guard krSimplifiedDue "ordinaryFreight" 120000000 == some 3600000

end KrGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (KrGlobal.Consumption.krDate "2025-01-31") && !(KrGlobal.Consumption.krDate "2025-01-32")
#guard (KrGlobal.Consumption.krDate "2025-02-28") && !(KrGlobal.Consumption.krDate "2025-02-29")
#guard (KrGlobal.Consumption.krDate "2025-03-31") && !(KrGlobal.Consumption.krDate "2025-03-32")
#guard (KrGlobal.Consumption.krDate "2025-04-30") && !(KrGlobal.Consumption.krDate "2025-04-31")
#guard (KrGlobal.Consumption.krDate "2025-05-31") && !(KrGlobal.Consumption.krDate "2025-05-32")
#guard (KrGlobal.Consumption.krDate "2025-06-30") && !(KrGlobal.Consumption.krDate "2025-06-31")
#guard (KrGlobal.Consumption.krDate "2025-07-31") && !(KrGlobal.Consumption.krDate "2025-07-32")
#guard (KrGlobal.Consumption.krDate "2025-08-31") && !(KrGlobal.Consumption.krDate "2025-08-32")
#guard (KrGlobal.Consumption.krDate "2025-09-30") && !(KrGlobal.Consumption.krDate "2025-09-31")
#guard (KrGlobal.Consumption.krDate "2025-10-31") && !(KrGlobal.Consumption.krDate "2025-10-32")
#guard (KrGlobal.Consumption.krDate "2025-11-30") && !(KrGlobal.Consumption.krDate "2025-11-31")
#guard (KrGlobal.Consumption.krDate "2025-12-31") && !(KrGlobal.Consumption.krDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(KrGlobal.Consumption.krDate "2025-13-01") && !(KrGlobal.Consumption.krDate "2025-01-00")
-- B1 helper tests: end
