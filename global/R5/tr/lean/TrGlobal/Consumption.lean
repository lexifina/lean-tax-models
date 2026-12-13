import TrGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed

/-!
# Türkiye 2025: KDV (5111); ÖTV (5121): list (I) motor fuels, list (III) (A) drinks, (III) (B) cigarettes

Sources:
* Katma Değer Vergisi Kanunu No. 3065 (mevzuat.gov.tr PDF, registry copy `registry/afm_data/fetch/TR/tr_3065.pdf`)
  art. 28: "Katma değer vergisi oranı, vergiye tabi her bir işlem için % 10'dur. Cumhurbaşkanı bu oranı, dört katına
  kadar artırmaya, % 1'e kadar indirmeye … farklı vergi oranları tespit etmeye … yetkilidir": the rates are set by
  decision.
* Cumhurbaşkanı Kararı No. 7346 (Resmî Gazete 7 July 2023, No. 32241, `law/kdv_karar7346_rg20230707-11.pdf`, OCR in
  `law/kdv_karar7346_ocr.txt`) art. 1: in BKK 2007/13033 art. 1(1)(a) "%18" becomes "%20" (general rate) and (c) "%8"
  becomes "%10"; in force on the third day after publication (art. 3); no later change of the general rate before 2026
  was found in the 2025 Resmî Gazete indexes checked (none read): **grade B**.
* BKK 2007/13033 list II item 5 includes “iç ve dış giyim eşyası”; Decision 7346 art. 1(1)(c) makes the
  reduced rate 10 % from 10 July 2023. GİB's “Güncel KDV Oranları” compilation (17 February 2025) confirms both
  for 2025. The GİB decision index through 22 November 2026 lists no later change to the rate decision. Generic
  `clothing` is placed in list II for both years. Remaining list I and II classifications have not been read.
* ÖTV (Özel Tüketim Vergisi Kanunu No. 4760), list (III) (A), non-alcoholic drinks: mevzuat.gov.tr text archived
  2023-07-12 (`law/mevzuat_4760_wayback20230712.txt`), "Uygulanacak Vergi Oranı (%)": 20.09 fruit juices with added
  sugar 10; 22.02 sweetened/flavoured waters and other non-alcoholic drinks 10; 2202.10.00.00.11 sade gazozlar 10,
  .12 meyvalı gazozlar 10, .13 kolalı gazozlar 35; 2202.91 alkolsüz biralar 10; no minimum specific amount. Footnote
  81: set by CK 540 (RG 31/12/2018, 4. Mük.) from 2019-01-01. GİB's list of ÖTV Presidential decisions
  (`law/gib_cbk_4760_list_20261121.json`) has no list (III) (A) decision on these goods between CK 540 and CK 10799
  (RG 31/12/2025, 5. Mük., in force that day, re-setting the same 10 / 35 %); CK 9309 (RG 25/12/2024) touched only
  spirits and nargile tobacco. Base (art. 11): the sale price before ÖTV; KDV is charged on the ÖTV-inclusive price
  (KDV Law art. 21): `beforeTax` with `vatBp` 2000 (the KDV rate this model applies to every good). Canonical
  `softDrinks` = separately listed sade/meyvalı gazoz (10 %); the TR-specific sub `cola` = separately listed kolalı gazoz (35 %). Broad `sweetenedDrinks`/`energyDrinks` require packaged or wholesale delivery and exclusion-class facts not in SpendX, so they remain unread. Official GİB 2025/2026 words, URLs, hashes and conditions: owners/TR/DRINK_SCOPE_2025_2026.md.
* ÖTV list (III) (B), cigarettes (2402.20, and 2402.90 substitute cigarettes): 4760 art. 11(2)(b) (asgari maktu
  per stick, maktu per 20-stick pack, pro rata for other packs), 11(4) (base: retail price to the final consumer,
  tax-inclusive: `.retail`), 11(5) (maktu plus the ad valorem tax, the latter not less than the asgari amount), so
  `ÖTV = maktu/20 · n + max(rate · price, asgari · n)` = kernel `max(specific + adValorem, minimum)` with
  `minimum = asgari + maktu/20` per stick. Art. 12(3): the asgari and maktu amounts last set are deemed revalued in
  January and July by TÜİK's six-month PPI change, from the day it is announced, unless a decision suspends it.
  Chain for 2025 (decisions in `law/`, scans read with tesseract, `law/*_ocr.txt`):
  - CK 8001 (RG 28/12/2023, from 1/1/2024): 57 %, asgari 1,4249, maktu 4,8058; art. 2 suspends 12(3) for Jan-Jun 2024.
  - 3/7/2024 revaluation +19,49 % (GİB e-beyanname notice of 02.08.2024, `law/gib_duyuru_otv3b_2024_2025.json`;
    the same 19,49 appears as June 2024's change from December in TÜİK's June 2025 table): asgari 1,7026.
  - CK 8958 (RG 14/9/2024, in force that day): 53,5 %, maktu 7,8000; asgari kept (GİB explanatory note).
  - 3/1/2025 revaluation +7,56 % (GİB e-beyanname notice of 03.02.2025, "03/01/2025 tarihinden itibaren ... %7,56"):
    asgari 1,8313, maktu 8,3896 (GİB printed list III(B)). CK 9309 (RG 25/12/2024) changed only spirits and nargile tobacco, no suspension.
  - CK 9583 (RG 15/3/2025, in force that day): 50 %, maktu 10,5000; asgari kept (GİB note and notice of 01.04.2025).
  - 3/7/2025 revaluation +15,71 %: TÜİK Yİ-ÜFE bulletin June 2025 (No. 53867, released 2025-07-03 10:00; an archived copy
    2025-08-05, `law/tuik_yiufe_haziran2025_wayback20250805.html`): "Aralık ayına göre %15,71"; no decision suspends
    July 2025 (GİB list of ÖTV decisions): GİB prints asgari 2,1189, maktu 12,1495.
  - CK 10520 (RG 24/10/2025, in force that day): 45 %, asgari 1,9750 (GİB note: lowered, consistent with GİB 2,1189
    before), maktu 16,0000.
  - CK 10799 (RG 31/12/2025, 5. Mük., in force that day): 45 %, asgari 1,9750, maktu 17,2720.
  The GİB dated list III(B) PDFs print the 2025 cigarette amounts directly; those printed four-decimal amounts
  govern where a half-up calculation differs. Other tobacco (24.03, per gram; cigars) is not computed.
* List (I) fuels: computed since pass 3n (section "List (I): motor fuels" below). List (III) (A) alcohol: computed since
  pass 3l (section "List (III) (A): alcoholic beverages" below).
-/

namespace TrGlobal
open TaxKernel TaxKernel.Global R5Common

def kdvGeneral : Int := 2000

def kdv : Vat :=
  { name := "Katma Değer Vergisi (KDV)", standard := kdvGeneral, reduced := 1000,
    classOf := fun good => if good == .clothing then .reduced else .standard }

-- provenance: property (well-formedness of the parameter record)
theorem kdv_valid : TaxKernel.Global.Vat.wf kdv = true := by decide

def otvOf (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "Özel Tüketim Vergisi (III) sayılı liste", adValoremBp := bp,
    valueBase := .beforeTax, vatBp := kdvGeneral,
    statute := s!"ÖTV Kanunu (III) sayılı liste (A) cetveli, CK 540 (2019): {what}" }

/-! Separately listed “2202.10.00.00.11 Sade gazozlar”/“.12 Meyvalı gazozlar” 10 %;
“2202.10.00.00.13 Kolalı gazozlar” 35 %. GİB list III(A) effective 3/1/2025:
https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03012025_3sayili.pdf
SHA-256 b06f2ccb5a261ad6016390c5655de1ceefe5239989b31cdf087bc9f0ddc1565c;
effective 31/12/2025 and 3/7/2026 lists repeat the distinct 10/35 % rows (source ledger). -/
def otv : List ExciseRule :=
  [otvOf "softDrinks" 1000 "2202.10.00.00.11-12 sade/meyvalı gazozlar 10 %",
   otvOf "cola" 3500 "2202.10.00.00.13 kolalı gazozlar 35 %"]

/-- Four-decimal half-up revaluation (art. 12(3)): `a` and the result in 1/10000 TL, `pctE2` the PPI change in 1/100 %. -/
def reval (a pctE2 : Int) : Int := (a * (10000 + pctE2) + 5000) / 10000

/-- List (III) (B) cigarettes in a window: `rateBp` ad valorem on the retail price, asgari per stick and maktu per
20-stick pack in 1/10000 TL. -/
def sigara (fromD toD : Option TaxKernel.Global.CalDay) (rateBp asgariE4 maktuE4 : Int) (what : String) : ExciseRule :=
  { good := .cigarettes, name := "Özel Tüketim Vergisi (III) sayılı liste (B) cetveli",
    perUnitNum := maktuE4, perUnitDen := 200000, adValoremBp := rateBp, valueBase := .retail,
    minNum := asgariE4 * 20 + maktuE4, minDen := 200000, validFrom := fromD, validTo := toD,
    statute := s!"ÖTV Kanunu art. 11(2)(b), (4), (5), 12(3); 2402.20: {what}" }

def asgari24 : Int := reval 14249 1949   -- 3/7/2024
def asgari25a : Int := reval asgari24 756  -- 3/1/2025
/-! GİB list III(B), 3/1/2025: “2402.20 Tütün içeren sigaralar 53,5 1,8313 8,3896”.
PDF https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03012025_3sayili.pdf
SHA-256 b06f2ccb5a261ad6016390c5655de1ceefe5239989b31cdf087bc9f0ddc1565c. -/
def maktu25a : Int := 83896 -- printed “8,3896” TL per 20-stick package
/-! GİB list III(B), 3/7/2025: “2402.20 Tütün içeren sigaralar 50 2,1189 12,1495”.
PDF https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03072025_3sayili.pdf
SHA-256 7cd3bb549deacff6d6fd6815b5bf08fc97213688d1c0f8f61d1e35a74ff284be. -/
def asgari25b : Int := 21189 -- printed “2,1189” TL per cigarette
def maktu25b : Int := 121495 -- printed “12,1495” TL per 20-stick package

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard asgari24 == 17026
#guard (asgari25a, maktu25a) == (18313, 83896)
#guard (asgari25b, maktu25b) == (21189, 121495)

def tobacco : List ExciseRule :=
  [sigara none (some (TaxKernel.Global.CalDay.ymd 2025 1 3)) 5350 asgari24 78000 "CK 8958 53,5 %, maktu 7,80; asgari 1,4249 (CK 8001) +19,49 % (3/7/2024)",
   sigara (some (TaxKernel.Global.CalDay.ymd 2025 1 3)) (some (TaxKernel.Global.CalDay.ymd 2025 3 15)) 5350 asgari25a maktu25a "53,5 %; GİB list III(B) 3/1/2025, asgari 1,8313 and maktu 8,3896",
   sigara (some (TaxKernel.Global.CalDay.ymd 2025 3 15)) (some (TaxKernel.Global.CalDay.ymd 2025 7 3)) 5000 asgari25a 105000 "CK 9583 50 %, maktu 10,50 from 15/3/2025",
   sigara (some (TaxKernel.Global.CalDay.ymd 2025 7 3)) (some (TaxKernel.Global.CalDay.ymd 2025 10 24)) 5000 asgari25b maktu25b "50 %; GİB list III(B) 3/7/2025, asgari 2,1189 and maktu 12,1495",
   sigara (some (TaxKernel.Global.CalDay.ymd 2025 10 24)) (some (TaxKernel.Global.CalDay.ymd 2025 12 31)) 4500 19750 160000 "CK 10520 45 %, asgari 1,9750, maktu 16,00 from 24/10/2025",
   sigara (some (TaxKernel.Global.CalDay.ymd 2025 12 31)) none 4500 19750 172720 "CK 10799 45 %, asgari 1,9750, maktu 17,2720 from 31/12/2025"]

/-! ## List (III) (A): alcoholic beverages (pass 3l)

ÖTV Kanunu 4760 art. 11(2)(a) (mevzuat consolidation, an archived copy 2023-07-12, `law/mevzuat_4760_wayback20230712.txt`): the
asgari maktu amounts of list (III) (A) are per degree of alcohol in a litre for beer (2203.00), per litre for 22.04,
22.05 (2205.10.90.00.12 excepted) and 2206.00, and per litre of alcohol contained for the other goods. Applied rate and
amounts as set by **CK 5614** (RG 27/5/2022, footnotes 81, 83, 85 of the consolidation): beer 63 % / 4,4096; 22.04 wine
0 % / 21,6821; 2204.10 sparkling 146,4895; 22.05 221,0891; 2205.10.10 (≤ 18 %) 175,5698; 2205.10.90.00.12 (≥ 22 %),
2207.20, 22.08 602,4843; 2206.00 29,5849. CK 5614 suspended art. 12(3) for July-December 2022 except 2206.00 (GİB
notice 27/5/2022). Art. 12(3) PPI changes after that (TÜİK Yİ-ÜFE six-month change, from the announcement day):
3/7/2022 +61,68 % (2206.00 only; June 2024 bulletin table, Haziran 2022 column), 3/1/2023 +22,29 % (computed from the
Dec 2022 bulletin, +97,72 % on Dec 2021, and +61,68 %: 1,9772 / 1,6168), 3/7/2023 +14,82 %, 3/1/2024 +25,61 % (GİB
notice of 3/1/2024; CK 8001 suspended it for cigarettes only), 3/7/2024 +19,49 %, 3/1/2025 +7,56 %, 3/7/2025 +15,71 %.
**CK 9309** (RG 25/12/2024, in force on publication, no suspension) set 1.428,44 TL for 2205.10.90.00.12, 2207.20 and
22.08 (`law/ck9309_ocr.txt`). No other (III) (A) decision appears in GİB's notices from 2022 to 2025 (checked list of
`gibportal/duyuru` type 1). The 25/12/2024, 3/1/2025 and 3/7/2025 GİB list III(A) PDFs print the amounts directly; their
four-decimal figures control 2025 instead of a reconstruction from rounded PPI changes.
Beer: ÖTV = max(63 % of the price before ÖTV and KDV, asgari): with the price before taxes `b = n − ÖTV` (n net of
KDV) the ad valorem case is `0,63 n / 1,63`, so the duty is the larger of that and the asgari. Goods: `beer`;
`wine` (sub `""` 22.04, `"sparkling"` 2204.10, `"vermouth"` 22.05 by strength, `"fermented"` 2206.00);
`spirits` (22.08, per litre of pure alcohol). -/

/-- the PPI chain from the CK 5614 amount to 3/7/2024 (four steps; suspended July 2022) -/
def chain24 (a : Int) : Int := reval (reval (reval (reval a 2229) 1482) 2561) 1949

/-! GİB's original-language III(A) published rows, amounts in 1/10000 TL.
25/12/2024 https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/25122024_3sayili.pdf
SHA-256 749b930cedc5ec727825272fabb6abe37e3e4b6fec8b6928500b7a424b714cc2.
3/1/2025 https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03012025_3sayili.pdf
SHA-256 b06f2ccb5a261ad6016390c5655de1ceefe5239989b31cdf087bc9f0ddc1565c.
3/7/2025 https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03072025_3sayili.pdf
SHA-256 7cd3bb549deacff6d6fd6815b5bf08fc97213688d1c0f8f61d1e35a74ff284be.
The first argument is 0 for 1–2 Jan 2025, 1 for 3 Jan–2 Jul, 2 for 3 Jul–30 Dec.
Inputs are the already-declared eight product base amounts; no other product is introduced. -/
def publishedAlcohol25 (window : Nat) (a : Int) : Int :=
  match window, a with
  | 0, 92932 => 92928       -- “2203.00 Malttan üretilen biralar” “9,2928”
  | 1, 92932 => 99953       -- “2203.00 Malttan üretilen biralar” “9,9953”
  | 2, 92932 => 115655      -- “2203.00 Malttan üretilen biralar” “11,5655”
  | 0, 456945 => 456945     -- “22.04 Taze üzüm şarabı” “45,6945”
  | 1, 456945 => 491490     -- “22.04 Taze üzüm şarabı” “49,1490”
  | 2, 456945 => 568703     -- “22.04 Taze üzüm şarabı” “56,8703”
  | 0, 3087242 => 3087241   -- “2204.10 Köpüklü şaraplar” “308,7241”
  | 1, 3087242 => 3320636   -- “2204.10 Köpüklü şaraplar” “332,0636”
  | 2, 3087242 => 3842307   -- “2204.10 Köpüklü şaraplar” “384,2307”
  | 0, 4659418 => 4659415   -- “22.05 Vermut ve diğer taze üzüm şarapları” “465,9415”
  | 1, 4659418 => 5011666   -- “22.05 Vermut ve diğer taze üzüm şarapları” “501,1666”
  | 2, 4659418 => 5798998   -- “22.05 Vermut ve diğer taze üzüm şarapları” “579,8998”
  | 0, 3700106 => 3700103   -- “2205.10.10.00.00 ... % 18 veya daha az” “370,0103”
  | 1, 3700106 => 3979830   -- “2205.10.10.00.00 ... % 18 veya daha az” “397,9830”
  | 2, 3700106 => 4605061   -- “2205.10.10.00.00 ... % 18 veya daha az” “460,5061”
  | 0, 1008070 => 1008066   -- “2206.00 Fermente edilmiş diğer içecekler” “100,8066”
  | 1, 1008070 => 1084275   -- “2206.00 Fermente edilmiş diğer içecekler” “108,4275”
  | 2, 1008070 => 1254614   -- “2206.00 Fermente edilmiş diğer içecekler” “125,4614”
  | 0, 14284400 => 14284400 -- “22.08 ... damıtım yoluyla elde edilen alkollü içkiler” “1.428,4400”
  | 1, 14284400 => 15364300 -- “22.08 ... damıtım yoluyla elde edilen alkollü içkiler” “1.536,4300”
  | 2, 14284400 => 17778031 -- “22.08 ... damıtım yoluyla elde edilen alkollü içkiler” “1.777,8031”
  | 0, 12697261 => 12697257 -- “2208.90.48.00.11 Rakı” “1.269,7257”
  | 1, 12697261 => 13657169 -- “2208.90.48.00.11 Rakı” “1.365,7169”
  | 2, 12697261 => 15802710 -- “2208.90.48.00.11 Rakı” “1.580,2710”
  | _, _ => a

/-- Published GİB amount window; 31/12/2025 is governed separately by CK10799. -/
def alkWindows : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × (Int → Int)) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 1 3)), publishedAlcohol25 0),
   ((some (TaxKernel.Global.CalDay.ymd 2025 1 3)), (some (TaxKernel.Global.CalDay.ymd 2025 7 3)), publishedAlcohol25 1),
   ((some (TaxKernel.Global.CalDay.ymd 2025 7 3)), (some (TaxKernel.Global.CalDay.ymd 2025 12 31)), publishedAlcohol25 2)]

/-- L057 D5: a window's start bound as text (`""`: open), for the statute citations -/
def dtxt (x : Option TaxKernel.Global.CalDay) : String := (x.map TaxKernel.Global.CalDay.iso).getD ""

def alcoholSource25 (fromD : Option TaxKernel.Global.CalDay) : String :=
  if fromD.isNone then "GİB list III(A) 25/12/2024" else
  if fromD == some (TaxKernel.Global.CalDay.ymd 2025 1 3) then "GİB list III(A) 3/1/2025" else
  "GİB list III(A) 3/7/2025"

def ickiRule (good : Good) (sub : String) (lo hi : Int) (amtE4 : Int) (pure perDegree : Bool) (fromD toD : Option TaxKernel.Global.CalDay) (what : String) :
    ExciseRule :=
  { good, sub, name := "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", minAbvBp := lo, maxAbvBp := hi,
    perUnitNum := if perDegree then amtE4 * 100 else amtE4, perUnitDen := 10000, onPureAlcohol := pure || perDegree,
    validFrom := fromD, validTo := toD, vatBp := kdvGeneral,
    statute := s!"ÖTV Kanunu art. 11(2)(a), 12(3); (III) (A) {what}; window {dtxt fromD}..{dtxt toD}" }

/-- wine and spirits rules of one window, most specific first (applied with `firstOnly`) -/
def ickiIn (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × (Int → Int)) : List ExciseRule :=
  let (f, t, up) := w
  let s9309 := up 14284400
  let rules := [ickiRule .wine "sparkling" (-1) 100000 (up (chain24 1464895)) false false f t "2204.10 köpüklü şaraplar (CK 5614 146,4895)",
   ickiRule .wine "vermouth" (-1) 1800 (up (chain24 1755698)) false false f t "2205.10.10 ≤ 18 % (CK 5614 175,5698)",
   ickiRule .wine "vermouth" 2199 100000 s9309 true false f t "2205.10.90.00.12 ≥ 22 %, per litre of alcohol (CK 9309 1.428,44)",
   ickiRule .wine "vermouth" 1800 2199 (up (chain24 2210891)) false false f t "22.05 (CK 5614 221,0891)",
   ickiRule .wine "fermented" (-1) 100000 (up (chain24 (reval 295849 6168))) false false f t "2206.00 (CK 5614 29,5849; +61,68 % 3/7/2022)",
   ickiRule .wine "" (-1) 100000 (up (chain24 216821)) false false f t "22.04 şaraplar (CK 5614 21,6821)",
   ickiRule .spirits "raki" (-1) 100000 (up (chain24 6024843)) true false f t "2208.90.48.00.11 / 2208.90.71.00.11 rakı, per litre of alcohol (CK 5614 602,4843 with the art. 12 (3) changes; CK 9309 re-set 22.08 except rakı)",
   ickiRule .spirits "" (-1) 100000 s9309 true false f t "22.08 / 2207.20, per litre of alcohol (CK 9309 1.428,44)"]
  rules.map fun r => { r with statute := r.statute ++ "; " ++ alcoholSource25 f }

/-- beer: asgari per degree and litre, and the 63 % ad valorem rule on the price before ÖTV and KDV -/
def biraAsgari (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × (Int → Int)) : ExciseRule :=
  let (f, t, up) := w
  let r := ickiRule .beer "" (-1) 100000 (up (chain24 44096)) false true f t "2203.00 biralar, per degree and litre (CK 5614 4,4096; 63 %)"
  { r with statute := r.statute ++ "; " ++ alcoholSource25 f }

def biraOran (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × (Int → Int)) : ExciseRule :=
  let (f, t, _) := w
  { good := .beer, name := "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", adValoremBp := 6300,
    valueBase := .beforeTax, vatBp := kdvGeneral, validFrom := f, validTo := t }

def biraCharges (g : CanonGlobal) : List Charge :=
  alkWindows.flatMap fun w =>
    let sp := biraAsgari w
    let ad := biraOran w
    (consumptionX g).filterMap fun (s, x) =>
      if sp.appliesTo g.year s x then
        let sx := sp.scaled g.year s x
        some (exciseCharge sp.name sx.1 (max (ad.dutyOn sx.1 sx.2) (sp.dutyOn sx.1 sx.2)) sp.statute)
      else none

/-! ### Amounts set by decision (CK 10799), shared with key 2026

CK 10799 art. 2 (1) (RG 31/12/2025 5. Mük., in force on publication; `y2026/research/src/tr/20251231M5-5_ocr.txt`)
re-set every (III) (A) amount, so its amounts apply from 31/12/2025: the 2025 model answers that day with them
(`alkW31`), key 2026 from 1/1/2026 (FIXES_2025 row 92, FINDINGS TR 2025-FIX-1). -/

/-- one window of (III) (A) amounts in 1/10000 TL: beer per degree-litre, wine, sparkling, 22.05, 2205.10.10 (≤ 18 %),
2206.00 per litre, spirits and rakı per litre of alcohol -/
structure AlkAmounts where
  beer : Int
  wine : Int
  sparkling : Int
  vermouth : Int
  vermouth18 : Int
  fermented : Int
  spirits : Int
  raki : Int
deriving Repr, BEq, Inhabited

/-- CK 10799 art. 2 (1), from 31/12/2025 -/
def alk10799 : AlkAmounts :=
  { beer := 124849, wine := 613914, sparkling := 4147770, vermouth := 6260018, vermouth18 := 4971163,
    fermented := 1354355, spirits := 19191384, raki := 17059025 }

def ickiIn26 (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String) : List ExciseRule :=
  let (f, t, a, src) := w
  [ickiRule .wine "sparkling" (-1) 100000 a.sparkling false false f t s!"2204.10 köpüklü şaraplar ({src})",
   ickiRule .wine "vermouth" (-1) 1800 a.vermouth18 false false f t s!"2205.10.10 ≤ 18 % ({src})",
   ickiRule .wine "vermouth" 2199 100000 a.spirits true false f t s!"2205.10.90.00.12 ≥ 22 %, per litre of alcohol ({src})",
   ickiRule .wine "vermouth" 1800 2199 a.vermouth false false f t s!"22.05 ({src})",
   ickiRule .wine "fermented" (-1) 100000 a.fermented false false f t s!"2206.00 ({src})",
   ickiRule .wine "" (-1) 100000 a.wine false false f t s!"22.04 şaraplar ({src})",
   ickiRule .spirits "raki" (-1) 100000 a.raki true false f t s!"2208.90.48.00.11 / 2208.90.71.00.11 rakı, per litre of alcohol ({src})",
   ickiRule .spirits "" (-1) 100000 a.spirits true false f t s!"22.08 / 2207.20, per litre of alcohol ({src})"]

def biraAsgari26 (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String) : ExciseRule :=
  let (f, t, a, src) := w
  ickiRule .beer "" (-1) 100000 a.beer false true f t s!"2203.00 biralar, per degree and litre; 63 % ({src})"

def biraOran26 (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String) : ExciseRule :=
  let (f, t, _, _) := w
  { good := .beer, name := "Özel Tüketim Vergisi (III) sayılı liste (A) cetveli", adValoremBp := 6300,
    valueBase := .beforeTax, vatBp := kdvGeneral, validFrom := f, validTo := t }

def biraChargesW (ws : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String)) (g : CanonGlobal) : List Charge :=
  ws.flatMap fun w =>
    let sp := biraAsgari26 w
    let ad := biraOran26 w
    (consumptionX g).filterMap fun (s, x) =>
      if sp.appliesTo g.year s x then
        let sx := sp.scaled g.year s x
        some (exciseCharge sp.name sx.1 (max (ad.dutyOn sx.1 sx.2) (sp.dutyOn sx.1 sx.2)) sp.statute)
      else none

/-- 31/12/2025: CK 10799 art. 2 (1), in force on its publication that day -/
def alkW31 : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String :=
  ((some (TaxKernel.Global.CalDay.ymd 2025 12 31)), none, alk10799, "CK 10799 art. 2 (1), RG 31/12/2025 5. Mük., in force that day")

def alcoholCharges (g : CanonGlobal) : List Charge :=
  biraCharges g ++ biraChargesW [alkW31] g ++ alkWindows.flatMap (fun w => exciseRuleCharges (ickiIn w) g (firstOnly := true))
    ++ exciseRuleCharges (ickiIn26 alkW31) g (firstOnly := true)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard chain24 44096 == 92932
#guard (alkWindows.map fun (_, _, up) => up (chain24 44096)) == [92928, 99953, 115655]
#guard (alkWindows.map fun (_, _, up) => up 14284400) == [14284400, 15364300, 17778031]
#guard (alkWindows.map fun (_, _, up) => up (chain24 216821)) == [456945, 491490, 568703]
#guard (alkWindows.map fun (_, _, up) => up (chain24 1464895)) == [3087241, 3320636, 3842307]
#guard (alkWindows.map fun (_, _, up) => up (chain24 2210891)) == [4659415, 5011666, 5798998]
#guard (alkWindows.map fun (_, _, up) => up (chain24 1755698)) == [3700103, 3979830, 4605061]
#guard (alkWindows.map fun (_, _, up) => up (chain24 (reval 295849 6168))) == [1008066, 1084275, 1254614]
-- 1 litre of 5 % beer on 1/8/2025 at 120 TL: asgari 11,5655 × 5 = 57,8275; 63 % case 0,63 × 100 / 1,63 = 38,65: 57
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (biraAsgari (alkWindows.getD 2 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 57
#guard (biraOran (alkWindows.getD 2 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 38
-- 0,7 l of 40 % spirits on 1/8/2025: 0,28 l × 1.777,8031 = 497,78
#guard ((ickiIn (alkWindows.getD 2 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 497
-- rakı (CK 5614 base; not re-set by CK 9309), GİB lists: 1.269,7257 / 1.365,7169 / 1.580,2710; CK 10799 1.705,9025
-- (CK 10799 set the 31/12/2025 amount separately; its printed 22.08 amount is 1.919,1384)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (alkWindows.map fun (_, _, up) => up (chain24 6024843)) == [12697257, 13657169, 15802710]
-- 1 l of 45 % rakı on 1/8/2025: 0,45 × 1.580,2710 = 711,12 (the 22.08 amount would give 800,01)
#guard ((ickiIn (alkWindows.getD 2 default)).getD 6 default).dutyOn { good := .spirits, amount := 1500, quantity := 1000, abvBp := 4500 } { sub := "raki" } == 711
#guard ((ickiIn (alkWindows.getD 2 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 1000, abvBp := 4500 } {} == 800
-- the 3/7/2025 window ends where CK 10799 starts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (alkWindows.getLast?.map (·.2.1)) == some alkW31.1
def alkProbe (d sub : String) : CanonGlobal :=
  match Lean.Json.parse (r#"{"id":"t","household":{"id":"t","adults":[{"age":40}]},"consumption":[{"good":"spirits","sub":""# ++ sub ++ r#"","amount":1500,"quantity":1000,"abvBp":4500,"date":""# ++ d ++ r#""},{"good":"beer","amount":120,"quantity":1000,"abvBp":500,"date":""# ++ d ++ r#""}]}"#) with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- 30/12/2025: beer 11,5655 × 5 = 57,8275, rakı 711,12; 31/12/2025 (CK 10799): beer 12,4849 × 5 = 62,42, rakı 0,45 × 1.705,9025 = 767,66
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (alcoholCharges (alkProbe "2025-12-30" "raki")).map (·.due) == [57, 711]
#guard (alcoholCharges (alkProbe "2025-12-31" "raki")).map (·.due) == [62, 767]
-- other spirits on 31/12/2025: 0,45 × 1.919,1384 = 863,61
#guard (alcoholCharges (alkProbe "2025-12-31" "")).map (·.due) == [62, 863]

/-! ## List (I): motor fuels (pass 3n)

ÖTV Kanunu 4760 art. 12(1): list (I) goods are taxed at the specific amounts set against them (per litre for petrol
and gas oil). **CK 9380** (RG 31/12/2024 No. 32769, in force on publication; GİB copy `law/tr_ck9380.pdf`, scanned,
`law/tr_ck9380_ocr.txt`; GİB explanatory note `law/tr_ck9380not.pdf`) art. 1, (A) cetveli: 2710.12.45 kurşunsuz benzin
95 oktan (also E10, others RON 95-98) **11,9819 TL/l**; 2710.12.49 kurşunsuz benzin 98 oktan **12,5605**; 2710.19.43.00.11
and 2710.20.11.00.11 motorin (≤ 0,001 % S) **11,2327**; art. 2: art. 12(5) not applied for January-June 2025.
Art. 12(5) (text as quoted in GİB's notices of 3/1/2024 and 3/7/2024, `law/tr_gib_duyuru1_otv.json`): the list (I)
amounts last set are deemed revalued in January and July by TÜİK's domestic PPI change over the last six months, from
the day it is announced. July 2025: TÜİK Yİ-ÜFE June 2025 (released 3/7/2025 10:00;
`law/tuik_yiufe_haziran2025_wayback20250805.html`, read in pass 3f): +15,71 % on December; no (I) decision between CK 9380 and CK 10799 in GİB's
list of ÖTV decisions (`law/gib_cbk_4760_list_20261121.json`): amounts from **3/7/2025** = CK 9380 × 1,1571 (4
decimal places taken under art. 12(5), as printed in the GİB 3/7/2025 list (I)(A): 13,8642 / 14,5337 / 12,9973. **CK 10799** (RG 31/12/2025, 5. Mük., in force on
publication, `law/ck10799_ocr.txt`): 95 oktan 14,8277, 98 oktan 15,5437, motorin 13,9006 from **31/12/2025**; its GİB
note (`law/tr_ck10799_abn.pdf`) says these are a 6,95 % rise in place of the PPI update due for July-December 2025,
i.e. on the July 2025 amounts: 14,8277 / 1,0695 = 13,8641, 15,5437 / 1,0695 = 14,5336, 13,9006 / 1,0695 = 12,9973,
consistent with the GİB 3/7/2025 list (I)(A) printed figures: **grade A**. Official list URL, version, hash and original Turkish amounts are in owners/TR/FUEL_SOURCE_2025.md. KDV is charged on the
ÖTV-inclusive price (the basket KDV line already reads the price paid). Goods: `petrol` (sub `""` = 95 oktan;
TR-specific sub `"98"`), `diesel` (motorin). Not computed: LPG/otogaz and natural gas (no kernel good), heating oil
(kalorifer yakıtı is taxed per kg), other list (I) goods. -/

/-! GİB (I)(A), “Yürürlük Tarihi: 3/7/2025”, original printed amounts beside the typed figures:
“2710.12.45.00.11 Kurşunsuz benzin 95 oktan” “13,8642” → 138642;
“2710.12.49.00.11 Kurşunsuz benzin 98 oktan” “14,5337” → 145337;
“2710.19.43.00.11 Motorin” “12,9973” → 129973.
https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/otv03072025_1sayili.pdf
SHA-256 ab7e9617396956d7050fe2ff15bad9037d50358b5de4e8be27eef26c080e5ff2.
Law 4760 art. 12(5): “virgülden sonraki dört hane dikkate alınır”. -/
/-- `(validFrom, validTo, petrol 95, petrol 98, motorin)` in 1/10000 TL per litre -/
def yakitWindows : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 7 3)), 119819, 125605, 112327),
   ((some (TaxKernel.Global.CalDay.ymd 2025 7 3)), (some (TaxKernel.Global.CalDay.ymd 2025 12 31)), 138642, 145337, 129973),
   ((some (TaxKernel.Global.CalDay.ymd 2025 12 31)), none, 148277, 155437, 139006)]

def yakitRule (good : Good) (sub : String) (amtE4 : Int) (fromD toD : Option TaxKernel.Global.CalDay) (what : String) : ExciseRule :=
  { good, sub, name := "Özel Tüketim Vergisi (I) sayılı liste", perUnitNum := amtE4, perUnitDen := 10000,
    validFrom := fromD, validTo := toD,
    statute := s!"ÖTV Kanunu art. 12(1), (5); (I) sayılı liste (A) cetveli {what}; window {dtxt fromD}..{dtxt toD}" }

/-- one window, most specific first (applied with `firstOnly`) -/
def yakitIn (w : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × Int × Int) : List ExciseRule :=
  let (f, t, b95, b98, mot) := w
  let src := if f == none then "CK 9380" else if t == none then "CK 10799" else "GİB list (I)(A) 3/7/2025 (art. 12(5))"
  [yakitRule .petrol "98" b98 f t s!"2710.12.49 kurşunsuz benzin 98 oktan ({src})",
   yakitRule .petrol "" b95 f t s!"2710.12.45 kurşunsuz benzin 95 oktan ({src})",
   yakitRule .diesel "" mot f t s!"2710.19.43.00.11 motorin ({src})"]

def fuelCharges (g : CanonGlobal) : List Charge :=
  yakitWindows.flatMap (fun w => exciseRuleCharges (yakitIn w) g (firstOnly := true))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard yakitWindows.getD 1 default == ((some (TaxKernel.Global.CalDay.ymd 2025 7 3)), (some (TaxKernel.Global.CalDay.ymd 2025 12 31)), 138642, 145337, 129973)
-- 40 l of 95 octane on 1/8/2025: 40 × 13,8642 = 554,568
#guard ((yakitIn (yakitWindows.getD 1 default)).getD 1 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {} == 554
-- 50 l of motorin on 1/3/2025: 50 × 11,2327 = 561,64
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((yakitIn (yakitWindows.getD 0 default)).getD 2 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {} == 561

def consumption : Family :=
  { name := "5111 KDV, 5121 ÖTV", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [kdv.basketCharge g.consumption "KDV Kanunu art. 28; BKK 2007/13033 art. 1(1)(a),(c), list II item 5; CK 7346 effective 10/7/2023: general 20 %, listed clothing 10 % (2025/2026)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [kdv.businessCharge g.company "KDV Kanunu arts. 1, 28, 29; BKK 2007/13033 art. 1(1)(a),(c), list II item 5; CK 7346: general 20 %, listed clothing 10 % (2025/2026)"] else [])
      ++ exciseRuleCharges otv g ++ exciseRuleCharges tobacco g ++ alcoholCharges g
      ++ fuelCharges g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good != .clothing) then
    ["KDV: list I and list II categories other than clothing are not classified; their standard-rate output requires category review"] else [])
  ++ (if g.consumption.any (fun s => s.good == .heatingOil || s.good == .tobaccoOther) then
    ["ÖTV list (I) heating oil (taxed per kg) and (III) (B) tobacco other than cigarettes: not computed"] else [])
  ++ (if g.consumption.any (fun s => (s.good == .petrol || s.good == .diesel) && s.quantity <= 0) then
    ["ÖTV list (I) fuels: line without quantity (ml): the specific amount per litre not applied"] else [])
  ++ (if g.consumption.any (fun s => (s.good == .beer || s.good == .wine || s.good == .spirits) && (s.quantity <= 0 || s.abvBp <= 0)) then
    ["ÖTV (III) (A) alcohol: line without quantity (ml) or strength (abvBp): the asgari maktu needs both"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes && s.quantity <= 0) then
    ["ÖTV cigarettes: line without quantity (sticks): maktu and asgari parts not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && TrGlobal.TrSub.ofText x.sub == TrGlobal.TrSub.unstated) then
    ["ÖTV: nonAlcoholic line without product class: no ÖTV applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && (TrGlobal.TrSub.ofText x.sub == TrGlobal.TrSub.«sweetenedDrinks» || TrGlobal.TrSub.ofText x.sub == TrGlobal.TrSub.«energyDrinks»)) then
    ["ÖTV list III(A) broad 20.09/22.02 drinks: packaged or wholesale delivery and excluded-product class not stated in the input contract; not computed"] else [])

-- BKK 2007/13033 list II item 5; CK 7346 art. 1: clothing 10 % from 10/7/2023, unchanged in 2025/2026 decision index.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kdv.embedded { good := .clothing, amount := 1100 } == 100
#guard kdv.embedded { good := .food, amount := 12000 } == 2000
-- cola 35 % before KDV: 162 paid = (100 + 35) × 1.20
#guard (otv.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 162 } { sub := "cola" } == 35
#guard (otv.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 132 } { sub := "softDrinks" } == 10
-- 20 sticks at 100 TL on 1/8/2025: maktu 12,1496 + max(50 % × 100, 2,1190 × 20 = 42,38) = 62
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((tobacco.getD 3 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 62
-- a cheap pack (60 TL) under CK 10520: maktu 16 + max(27, 1,975 × 20 = 39,5) = 55
#guard ((tobacco.getD 4 default).dutyOn { good := .cigarettes, amount := 60, quantity := 20000 } {}) == 55
#guard kdv.net { turnover := 1000, sales := [{ good := .other, net := 1000 }], inputs := [{ good := .other, net := 500 }] } == 100

end TrGlobal
