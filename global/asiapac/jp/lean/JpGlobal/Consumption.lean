import JpGlobal.Sub
import JpGlobal.Place
import JpGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed
import JpGlobal.ChargeIds

/-!
# Japan 2025: consumption tax and local consumption tax (5111), excises (5121)

Sources: e-Gov 法令API v2, each act as in force on 2025-07-01 (`asof=2025-07-01`; revision ids in the saved files
`jp/law/egov/*_2025-07-01.xml`, sha256 in `jp/law/egov/SHA256SUMS`).
* **消費税法 第29条**: 一 standard "百分の七・八"; 二 軽減対象課税資産の譲渡等 "百分の六・二四". **別表第一** 一 飲食料品 (food other
  than 酒類; dining in and catering excluded), 二 newspapers published twice a week or more under subscription.
  **第9条 (1)**: exemption of an enterprise whose 基準期間 taxable sales are "千万円以下". **第6条 + 別表第二**: no tax on
  三 interest and insurance premiums, 六 medical care under the health insurance acts, 十一 school education, 十三
  residential letting.
* **地方税法 第72条の83**: "地方消費税の税率は、七十八分の二十二とする" (of the national tax: 2.2 % and 1.76 %; together 10 % and
  8 %). The basket VAT is booked as 消費税 (78 %, central) and 地方消費税 (22 %, state).
* **租税特別措置法 第88条の8 (1)**: per kl of gasoline "揮発油税にあつては四万八千六百円 … 地方揮発油税にあつては五千二百円".
* **地方税法 附則第12条の2の8**: 軽油引取税 "当分の間、一キロリットルにつき、三万二千百円".
* **たばこ税法 第11条 (1)** "千本につき六千八百二円"; **地方税法 第74条の5** (道府県) "千本につき千七十円"; **第468条** (市町村)
  "千本につき六千五百五十二円".
* **平成10年法律第137号 第8条(1)**: たばこ特別税 "千本につき八百二十円"; ordinary manufactured cigarettes.
  https://laws.e-gov.go.jp/law/410AC0000000137 (e-Gov revision effective 2025-06-01, read asof 2025-07-01).
* **酒税法 第23条 (1)** per kl: 二 醸造酒類 (wine) 十万円; 三 蒸留酒類 二十万円, from 21 degrees plus 一万円 per degree above 20;
  **(3)** whisky, brandy and spirits under 37 degrees 三十七万円; explicit shochu uses (1)三.
  Non-sparkling distilled beverages under 13 degrees: 租税特別措置法87-2 and 2017 Act 4 Supplement91(2).
  Beer and declared happoshu subtypes: 2017 Act4 Supplement36(4),(5), read from the Diet official statute
  https://www.shugiin.go.jp/internet/itdb_housei.nsf/html/housei/19320170331004.htm .

**Vehicle taxes (5200, session 6, grade A; kernel 2.4.0 `VehicleTax`)**: 地方税法 (as at 2025-07-01, e-Gov):
* **art. 177-7 (1) 1 ロ** 自動車税種別割, private passenger cars, standard rate per year by displacement: up to 1 l
  25,000 yen; 1-1.5 l 30,500; 1.5-2 l 36,000; 2-2.5 l 43,500; 2.5-3 l 50,000; 3-3.5 l 57,000; 3.5-4 l 65,500; 4-4.5 l
  75,500; 4.5-6 l 87,000; above 6 l 110,000 (prefectural; (4): a prefecture may exceed the standard rate up to 1.5 times:
  the prefecture's ordinance rate was not read). Applied to cars first registered from 2020 (the main text's rates;
  cars registered before 1 October 2019 keep the earlier rates of the 2019 amending act's supplementary provisions, not
  read: such cars are listed as unmatched, grade C). Months held: art. 177-10 (monthly for registration after 1 April).
* **art. 463-15 (1) 2 ハ (1) (ii)** 軽自動車税種別割 (municipal), four-wheeled private passenger kei cars (up to 660 cm³):
  10,800 yen a year; applied to kei cars first registered from 2016 (earlier ones: supplementary provisions, not read).
* Electric cars: Tokyo private cars more than five years past the first-registration year are computed (Tokyo table); other electric cars and cars without a displacement: no rule computes them (grade C line).
-/

namespace JpGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "消費税及び地方消費税", standard := 1000, reduced := 800, threshold := 10000000,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .newspapers => .reduced
      | .rent | .health | .education | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

/-- 消費税 is 78 % of the combined rate (7.8 / 10 and 6.24 / 8); 地方消費税 the rest. -/
def national (x : Int) : Int := divR .down (x * 78) 100

def vatStatute : String := "消費税法 第29条, 別表第一, 第6条・別表第二, 第9条; 地方税法 第72条の83 (78分の22)"

def basketCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  let total := vat.basket g.consumption
  let base := isum (g.consumption.map (·.amount))
  [charge .vat "消費税" base id (fun _ => national total) (eventTag := some .basket) (bearer := .consumer) (statute := vatStatute),
   charge .vat "地方消費税" base id (fun _ => total - national total) (eventTag := some .basket) (level := .state)
     (bearer := .consumer) (statute := "地方税法 第72条の83")]

/-- Article 9 status facts for 2025. The base period is normally two fiscal years earlier
(Article 2(1)(14)); Article 9-2 tests the specified period separately. A true small-enterprise
status asserts that the other statutory exceptions do not apply throughout the represented period.
Official e-Gov text as of 2025-07-01: https://laws.e-gov.go.jp/law/363AC0000000108 . -/
def vatCompanyField (g : CanonGlobal) (key : String) : Bool :=
  ((g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? key).isOk

def vatCompanyFlag (g : CanonGlobal) (key : String) : Bool :=
  boolField (g.raw.getObjValD TaxKernel.K.«company».name) key false

def vatPeriodAmount (g : CanonGlobal) (key : String) : Int :=
  intField (g.raw.getObjValD TaxKernel.K.«company».name) key 0

def vatPeriodFacts (g : CanonGlobal) : Bool :=
  vatCompanyField g "vatBasePeriodTurnover" || vatCompanyField g "vatSpecifiedPeriodTurnover"
  || vatCompanyFlag g "vatInvoiceRegistered" || vatCompanyFlag g "vatExemptionWaived"
  || vatCompanyFlag g "vatSmallEnterprise"

def vatOrdinaryStatus (g : CanonGlobal) : Bool :=
  vatCompanyFlag g "vatInvoiceRegistered" || vatCompanyFlag g "vatExemptionWaived"
  || (vatCompanyField g "vatBasePeriodTurnover" && decide (vatPeriodAmount g "vatBasePeriodTurnover" > 10000000))
  || (vatCompanyField g "vatSpecifiedPeriodTurnover" && decide (vatPeriodAmount g "vatSpecifiedPeriodTurnover" > 10000000))

def vatExemptStatus (g : CanonGlobal) : Bool :=
  vatCompanyFlag g "vatSmallEnterprise"
  && vatCompanyField g "vatBasePeriodTurnover" && vatCompanyField g "vatSpecifiedPeriodTurnover"
  && !vatOrdinaryStatus g

def vatStatusUnresolved (g : CanonGlobal) : Bool :=
  g.entity == .company && vatPeriodFacts g &&
    (g.year != 2025 || decide (vatPeriodAmount g "vatBasePeriodTurnover" < 0)
      || decide (vatPeriodAmount g "vatSpecifiedPeriodTurnover" < 0)
      || (vatCompanyFlag g "vatSmallEnterprise" && vatOrdinaryStatus g)
      || !(vatOrdinaryStatus g || vatExemptStatus g))

def vatBusinessNet (g : CanonGlobal) : Int :=
  if !vatPeriodFacts g then vat.net g.company else
  if vatExemptStatus g then 0 else
  ({ vat with threshold := 0 } : Vat).net g.company

def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company && !g.company.sales.isEmpty && !vatStatusUnresolved g then
    let n := vatBusinessNet g
    let base := isum (g.company.sales.map (·.net))
    [charge .vat "消費税" base id (fun _ => national n) (eventTag := some .supplies) (bearer := .consumer) (statute := vatStatute),
     charge .vat "地方消費税" base id (fun _ => n - national n) (eventTag := some .supplies) (level := .state) (bearer := .consumer)
       (statute := "地方税法 第72条の83")]
  else []

/-- 酒税 per kl on distilled liquor (酒税法 第23条 (1) 三, (3)): whisky/brandy/spirits under 37 degrees 370 000. -/
def spiritsPerKl (abvBp : Int) : Int :=
  let deg := abvBp / 100
  if deg < 9 then 80000 else if deg < 13 then 10000 * deg
  else if deg < 37 then 370000 else 10000 * deg

/-- Explicit continuous/pot-distilled shochu: Article 23(1)(iii), with the non-sparkling
low-strength rule in Special Taxation Measures Act 87-2 and 2017 Act 4 Supplement 91(2).
https://laws.e-gov.go.jp/law/328AC0000000006
https://www.shugiin.go.jp/internet/itdb_housei.nsf/html/housei/19320170331004.htm -/
def shochuPerKl (abvBp : Int) : Int :=
  let deg := abvBp / 100
  if deg < 9 then 80000 else if deg < 13 then 10000 * deg
  else if deg < 21 then 200000 else 10000 * deg

/-- Standard release rates; producer approval/annual relief facts are not supplied by a basket.
2017 Act 4 Supplement 36(4), (5), applicable 2023-10-01 through 2026-09-30.
NTA 2025 Sake-no-shiori rate schedule and computed table independently confirm these values. -/
def beerRule (sub : String) (rate : Int) (maxAbv : Int := 100000) : ExciseRule :=
  { good := .beer, sub := sub, name := "酒税（発泡性酒類）", perUnitNum := rate,
    perUnitDen := 1000, maxAbvBp := maxAbv, validFrom := (some (TaxKernel.Global.CalDay.ymd 2023 10 1)), validTo := (some (TaxKernel.Global.CalDay.ymd 2026 10 1)),
    statute := "所得税法等の一部を改正する等の法律（平成29年法律第4号）附則36(4),(5); https://www.shugiin.go.jp/internet/itdb_housei.nsf/html/housei/19320170331004.htm" }

def beerRules : List ExciseRule :=
  [beerRule "happoshu_low_malt" 134250 999, beerRule "happoshu_new" 134250 999,
   beerRule "happoshu_mid_malt" 155000 999, beerRule "other_sparkling" 80000 999,
   beerRule "" 181000]

def distilledCharges (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter (fun (s, _) => s.good == .spirits)).map (fun (s, x) =>
    let rate := if JpGlobal.JpSub.ofText x.sub == JpGlobal.JpSub.«shochu_continuous» || JpGlobal.JpSub.ofText x.sub == JpGlobal.JpSub.«shochu_pot»
      then shochuPerKl s.abvBp else spiritsPerKl s.abvBp
    charge .excise "酒税（蒸留酒類）" s.quantity id
      (fun q => divR .down (q * rate) 1000000) (event := "spirits") (bearer := .consumer)
      (statute := "酒税法23(1)三,(3); 租税特別措置法87-2; 平成29年法律第4号附則91(2)"))

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "揮発油税", perUnitNum := 48600, perUnitDen := 1000, statute := "租税特別措置法 第88条の8 (1) (48 600円/kl)" },
      { good := .diesel, name := "軽油引取税", perUnitNum := 32100, perUnitDen := 1000, statute := "地方税法 附則第12条の2の8 (32 100円/kl)" },
      { good := .cigarettes, name := "たばこ税（国）", perUnitNum := 6802, perUnitDen := 1000, statute := "たばこ税法 第11条 (1) (千本につき6 802円)" },
      { good := .wine, name := "酒税（醸造酒類）", perUnitNum := 100000, perUnitDen := 1000, statute := "酒税法 第23条 (1) 二 (10万円/kl)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

def extraCharges (xs : List Spend) : List Charge :=
  (xs.filter (·.good == .petrol)).map (fun s => charge .excise "地方揮発油税" s.quantity id (fun q => divR .down (q * 5200) 1000000)
      (event := "petrol") (bearer := .consumer) (statute := "租税特別措置法 第88条の8 (1) (5 200円/kl)"))
  ++ (xs.filter (·.good == .cigarettes)).flatMap (fun s =>
      [charge .excise "道府県たばこ税" (chargeId := some JpGlobal.ChargeIds.tax2) s.quantity id (fun q => divR .down (q * 1070) 1000000) (event := "cigarettes") (level := .state)
         (bearer := .consumer) (statute := "地方税法 第74条の5 (千本につき1 070円)"),
       charge .excise "市町村たばこ税" (chargeId := some JpGlobal.ChargeIds.tax) s.quantity id (fun q => divR .down (q * 6552) 1000000) (event := "cigarettes") (level := .local)
         (bearer := .consumer) (statute := "地方税法 第468条 (千本につき6 552円)"),
       charge .excise "たばこ特別税" s.quantity id (fun q => divR .down (q * 820) 1000000) (event := "cigarettes")
         (bearer := .consumer) (statute := "平成10年法律第137号 第8条(1): 千本につき820円; https://laws.e-gov.go.jp/law/410AC0000000137")])


/- 地方税法附則第12条の4第1項・第3項, older private passenger cars. -/
def jpCarTaxOldPetrolHeavy : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.petrol, .lpg], regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)),
    when := [(.engineCcm, 660, 100000), (.age, 13, 100)],
    parts := [(.engineCcm, { bands := [(0, 33900), (1001, 39600), (1501, 45400), (2001, 51700), (2501, 58600),
      (3001, 66700), (3501, 76400), (4001, 87900), (4501, 101200), (6001, 127600)] })],
    level := .state, statute := "地方税法附則第12条の3第1項第1号・第12条の4第1項及び第3項" }

def jpCarTaxOldDieselHeavy : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.diesel, .other], regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)),
    when := [(.engineCcm, 660, 100000), (.age, 11, 100)],
    parts := [(.engineCcm, { bands := [(0, 33900), (1001, 39600), (1501, 45400), (2001, 51700), (2501, 58600),
      (3001, 66700), (3501, 76400), (4001, 87900), (4501, 101200), (6001, 127600)] })],
    level := .state, statute := "地方税法附則第12条の3第1項第2号・第12条の4第1項及び第3項" }

def jpCarTaxOldPetrol : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.petrol, .lpg], regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)),
    when := [(.engineCcm, 660, 100000), (.age, 0, 13)],
    parts := [(.engineCcm, { bands := [(0, 29500), (1001, 34500), (1501, 39500), (2001, 45000), (2501, 51000),
      (3001, 58000), (3501, 66500), (4001, 76500), (4501, 88000), (6001, 111000)] })],
    level := .state, statute := "地方税法附則第12条の4第1項" }

def jpCarTaxOldDiesel : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.diesel, .other], regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)),
    when := [(.engineCcm, 660, 100000), (.age, 0, 11)],
    parts := [(.engineCcm, { bands := [(0, 29500), (1001, 34500), (1501, 39500), (2001, 45000), (2501, 51000),
      (3001, 58000), (3501, 66500), (4001, 76500), (4501, 88000), (6001, 111000)] })],
    level := .state, statute := "地方税法附則第12条の4第1項" }

def jpCarTaxOldUnincreased : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.hybrid, .pluginHybrid, .cng, .hydrogen],
    regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)), when := [(.engineCcm, 660, 100000)],
    parts := [(.engineCcm, { bands := [(0, 29500), (1001, 34500), (1501, 39500), (2001, 45000), (2501, 51000),
      (3001, 58000), (3501, 66500), (4001, 76500), (4501, 88000), (6001, 111000)] })],
    level := .state, statute := "地方税法附則第12条の4第1項及び第3項" }


/-- Dates in the 2019 transition year need month/day to select the statutory table. -/
def jpCarTax2019 : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.petrol, .diesel, .hybrid],
    regFromDate := (some (TaxKernel.Global.CalDay.ymd 2019 10 1)), regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 12 31)), when := [(.engineCcm, 660, 100000)],
    parts := [(.engineCcm, { bands := [(0, 25000), (1001, 30500), (1501, 36000), (2001, 43500), (2501, 50000),
      (3001, 57000), (3501, 65500), (4001, 75500), (4501, 87000), (6001, 110000)] })],
    level := .state, statute := "地方税法第177条の7第1項第1号ロ・附則第12条の4第1項" }

/-- 地方税法 art. 177-7 (1) 1 ロ: 自動車税種別割, private passenger cars, standard rates by displacement (cm³). -/
def jpCarTax : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], regFrom := 2020, when := [(.engineCcm, 660, 100000)],
    parts := [(.engineCcm, { bands := [(0, 25000), (1001, 30500), (1501, 36000), (2001, 43500), (2501, 50000),
      (3001, 57000), (3501, 65500), (4001, 75500), (4501, 87000), (6001, 110000)] })],
    level := .state, statute := "地方税法 第177条の7 第1項第1号ロ (自家用乗用車, 標準税率)" }

/-- 地方税法 art. 463-15 (1) 2 ハ (1) (ii): 軽自動車税種別割, four-wheeled private passenger kei cars, 10,800 yen. -/
def jpKeiTax : VehicleTax :=
  { name := "軽自動車税種別割", kinds := [.car], regFrom := 2016, when := [(.engineCcm, 0, 660)], fixed := 10800,
    proRata := false, level := .local, statute := "地方税法 第463条の15 第1項第2号ハ(1)(ii) (四輪乗用自家用)" }

/-- Q79 prepared fix (28 Nov 2026): Tokyo electric private passenger cars. 地方税法 art. 177-7 (5): 「道府県は、第一項各号に
掲げる自動車以外の自動車及び同項各号に掲げる自動車で当該各号の区分により難いものについては、同項各号の区分とは別に、用途、
総排気量、定格出力、…により区分を設けて、種別割の税率を定めることができる」 (e-Gov, as at 2025-04-01): an electric car has
no displacement, so its class is the prefecture's. Tokyo (主税局 「自動車税種別割」 page, section 7 税率表, row 「乗用車 電気自動車」,
fetched 28 Nov 2026; the ordinance text itself not read): 自家用 令和元年9月30日以前 初回新規登録 29,500 円, 令和元年10月1日以後
25,000 円 (営業用 7,500: not used here). Same page, section 9 ZEV導入促進税制 (都独自の課税免除): electric cars first registered
in FY2009 (平成21年度) to FY2030 (令和12年度) are exempt at registration and for the following five fiscal years, so these
charges select only a car more than five years past its first-registration year (`age` above 5); a younger electric car
stays grade C (the exemption window, not decided here). Region "JP-13" (Tokyo) only: other prefectures' ordinances not read.
No 重課 for electric cars (附則12条の4第3項 excludes 電気自動車). -/
def jpCarTaxElectricTokyoOld : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.electric], region := JpGlobal.JpPlace.tokyoIso.text, regToDate := (some (TaxKernel.Global.CalDay.ymd 2019 9 30)),
    when := [(.age, 5, 1000)], fixed := 29500, level := .state,
    statute := "地方税法第177条の7第5項; 東京都主税局 税率表 乗用車 電気自動車 自家用 令和元年9月30日以前初回新規登録 29,500円; ZEV導入促進税制の免除期間経過後" }

def jpCarTaxElectricTokyo : VehicleTax :=
  { name := "自動車税種別割", kinds := [.car], fuels := [.electric], region := JpGlobal.JpPlace.tokyoIso.text, regFromDate := (some (TaxKernel.Global.CalDay.ymd 2019 10 1)),
    when := [(.age, 5, 1000)], fixed := 25000, level := .state,
    statute := "地方税法第177条の7第5項; 東京都主税局 税率表 乗用車 電気自動車 自家用 令和元年10月1日以後初回新規登録 25,000円; ZEV導入促進税制の免除期間経過後" }

def jpVehicleTaxes : List VehicleTax := [jpCarTaxOldPetrolHeavy, jpCarTaxOldDieselHeavy, jpCarTaxOldPetrol, jpCarTaxOldDiesel, jpCarTaxOldUnincreased, jpCarTax2019, jpCarTax, jpKeiTax, jpCarTaxElectricTokyoOld, jpCarTaxElectricTokyo]

def families : List Family :=
  [{ name := "5111 消費税・地方消費税, 5121 揮発油税・地方揮発油税・軽油引取税・たばこ税・酒税", covers := [.vat, .excise, .useOfGoods],
     run := fun _ g _ =>
       basketCharges g
       ++ businessCharges g
       ++ excise.charges g.consumption
       ++ extraCharges g.consumption
       ++ exciseRuleCharges beerRules g (firstOnly := true)
       ++ distilledCharges g
       ++ vehicleTaxCharges jpVehicleTaxes g }]

def absent : List Absent :=
  []

def notes : List String := ["JP 5111/5121: e-Gov texts as in force 2025-07-01", "JP 5200: 地方税法 art. 177-7, 463-15 and Supplementary Provisions arts. 12-3/12-4 (2025 rates); e-Gov https://laws.e-gov.go.jp/law/325AC0000000226; 2019 registrations without month/day cross the rate-transition date and remain grade C", "JP 5200: generic hybrid input is treated as the gasoline-electric vehicle excluded from the aged-car increase under art. 12-4(3)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if vatStatusUnresolved g then ["5111 grade C: Article 9/9-2 status facts incomplete, inconsistent, or outside the validated 2025 period; establish base/specified-period eligibility and effective registration/election"] else []) ++
  (if g.consumption.any (fun s => s.good == .beer) then ["Beer standard rates for 2023-10-01 through 2026-09-30; happoshu malt bands require explicit sub; producer-specific relief under Special Taxation Measures Act 87 requires approval and annual facts"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits) then ["Distilled liquor is treated as non-sparkling whisky/brandy/spirits unless sub specifies shochu_continuous or shochu_pot; annual producer relief is not inferred"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurant meals at 10 % (dining in); take-away food is in `food` (8 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines) then ["medicines at 10 % (over the counter); prescriptions under health insurance belong to `health` (exempt)"] else [])
  ++ vehicleTaxUnknown "自動車税・軽自動車税種別割" jpVehicleTaxes g
  ++ vehicleTaxUnmatched "自動車税・軽自動車税種別割" jpVehicleTaxes g
  ++ (if g.vehicles.any (fun v => v.firstRegYear == 2019 && v.firstRegMonth == 0) then ["5200 registration in 2019: first-registration month/day needed to apply the 地方税法附則第12条の4 transition"] else [])
  ++ (if g.vehicles.isEmpty then [] else ["vehicle taxes at the standard rates of 地方税法 art. 177-7 / 463-15 (the prefecture's or municipality's ordinance rates not read); 自動車重量税 (national, at inspection) and the 環境性能割 on acquisition not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1080 } == 80
#guard (basketCharges { id := "x", household := { id := "x" }, consumption := [{ good := .clothing, amount := 110000 }] }).map (·.due) == [7800, 2200]
#guard vat.net { turnover := 10000000, sales := [{ good := .other, net := 10000000 }] } == 0
#guard excise.duty { good := .petrol, amount := 17500, quantity := 100000 } == 4860
#guard (extraCharges [{ good := .cigarettes, amount := 600, quantity := 20000 }]).map (·.due) == [21, 131, 16]
#guard spiritsPerKl 4000 == 400000
#guard spiritsPerKl 2500 == 370000
#guard spiritsPerKl 1500 == 370000
#guard (jpCarTax.parts.head?.map (fun p => p.2.bands.length)) == some 10
#guard jpKeiTax.fixed == 10800

end JpGlobal.Consumption

-- B6 statute tests: begin (yen, household lines read by parseGlobal; expected values by arithmetic from the anchored rate (JpGlobal/Anchors.lean) and 酒税法第23条; not the model's output)
section B6Shochu
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- 酒税法第23条 (3): 単式 / 連続式蒸留焼酎 200,000円 a kl at 20 degrees plus 10,000円 for each degree above 20.
   1.8 l at 25 %: 250,000 x 1.8 / 1,000 = 450; 0.72 l at 35 %: 350,000 x 0.72 / 1,000 = 252. -/
-- provenance: statute (酒税法第23条第3項, via anchor anchor_JpGlobal_Consumption_shochuPerKl)
#guard (JpGlobal.Consumption.distilledCharges (b6g "{\"id\":\"j\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"shochu_pot\",\"amount\":3000,\"quantity\":1800,\"abvBp\":2500},{\"good\":\"spirits\",\"sub\":\"shochu_continuous\",\"amount\":2000,\"quantity\":720,\"abvBp\":3500}]}")).map (·.due) == [450, 252]
end B6Shochu
-- B6 statute tests: end
