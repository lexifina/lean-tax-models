import FiGlobal.Y2026.Pit.Assess

-- Copied from the vendored 1.x `FiTax/Years.lean` by y2026/tools/pit_copy.py (namespace FiTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# FiTax26.Years: tax years 2022, 2023 and 2024 (round 8, 2026-11-19)

The 2025 model keeps its constants and proofs; an earlier year goes through the per-year record `YP` and `stageY`,
which follows `Assess.stage` step by step with that year's parameters and the earned-income deduction (TVL 105 a §,
2023-2024 wording). Sources (saved in `refs/years/`, `refs/tvl_current.txt`, `refs/yle_484_2012.dec.txt`):
* State scale: Laki vuoden 2024 tuloveroasteikosta 1193/2023: 0 -> 12,64 %; 20 500 -> 19 %; 30 500 -> 30,25 %;
  50 400 -> 34 %; 88 200 -> 42 %; 150 000 -> 44 %.
* TVL 105 a § [L 20.12.2022/1123] (in force 2023-2024, repealed by 702/2024): "Vähennys on 51 prosenttia ...
  tulojen 2 500 euroa ylittävältä osalta tulojen 7 230 euron määrään saakka ja sen ylittävältä osalta 28 prosenttia.
  Vähennyksen enimmäismäärä on kuitenkin 3 570 euroa. ... puhtaan ansiotulon ylittäessä 14 000 euroa vähennyksen
  määrä pienenee 4,5 prosentilla"; deducted "Verovelvollisen puhtaasta ansiotulosta" (state and municipal).
* TVL 106 § [1194/2023]: "3 980 euron", 18 %.
* TVL 125 § [1194/2023]: "12 prosenttia ... enimmäismäärä ... 2 140 euroa ... ylittäessä 23 420 euroa ... 2,03
  prosentilla ... ylittää 71 900 euroa ... 1,21 prosentilla"; "korotetaan 1 200 eurolla, jos ... täyttänyt 65 vuotta
  ennen verovuoden alkua"; no child increase (added by 702/2024 from 2025).
* Yleisradioverolaki 2 § (wording replaced by 920/2024 from 2025): "2,5 prosenttia ... 14 000 euroa ylittävästä
  osasta ... ei ... 163 euroa enempää".
* STM 1008/2023: TyEL "7,15" / "8,65"; laki 1127/2023: "Palkansaajan työttömyysvakuutusmaksu vuonna 2024 on 0,79
  prosenttia"; VN 1026/2023: sairaanhoitomaksu "0,51 prosenttia", other earned income "1,48 prosenttia",
  päivärahamaksu "1,01 prosenttia ... vähintään 16 499 euroa".
* Helsinki 2024: "Helsinki 5,30" (LUETTELO kuntien ja seurakuntien tuloveroprosenteista vuonna 2024, 1038/2023);
  weighted average 2024: 7,47 % (Kuntaliitto, Kuntien veroprosentit 2025, table "2024 7,47").
* Lapsilisä 2024 (lapsilisälaki 7 § [1299/2023]): base amounts as 2025; single-parent supplement "73,30 eurolla";
  under-3 increase (+26,00 €) "sovelletaan 1.4.2024 lähtien" (9 months).
Not sourced for 2022-2024 (2025 rules used, stated in `unsupported`): the deficit credit's first-home
increase (131 § 3-5 mom, repealed from 2025). Capital income tax (124 § 2 mom, 785/2012) and the eläketulon lisävero
(124 § 4 mom, 1510/2016) have the same wording in 2022-2025 (round 10). -/

namespace FiTax26
open TaxKernel

structure YP where
  year : Nat
  sched : Schedule
  ansio : Bool
  basicFull : Int
  wcRate : Int
  wcMax : Int
  wcTaper : Schedule
  wcAge65 : Int
  /-- 2023 only (125 § 3 mom [1123/2022]): +200 € from 60, +400 € from 62 "ennen verovuoden alkua" -/
  wcAge60 : Int := 0
  wcAge62 : Int := 0
  /-- 2022: the work-income credit base starts at 2 500 € ("tulojen 2 500 euroa ylittävältä osalta") -/
  wcBase : Int := 0
  /-- 2022: separate state and municipal bases (ansiotulo- and perusvähennys in municipal taxation only) -/
  split : Bool := false
  /-- 2022: the scale as printed (lower limit, tax at the limit, rate above), cents and bp; empty = `sched` -/
  tab : List (Int × Int × Int) := []
  /-- months of lapsilisä paid in the year (2022: December paid twice, 983/2022) -/
  cbMonths : Int := 12
  yleThr : Int
  yleMx : Int
  tyelR : Int
  tyel53R : Int
  unempR : Int
  dailyR : Int
  dailyLim : Int
  medR : Int
  medExtraR : Int
  helsinki : Int
  average : Int
  cbSingle : Int
  /-- months of the year with the under-3 increase -/
  under3Months : Nat

def yp2024 : YP :=
  { year := 2024,
    sched := Schedule.ofList [(0, 1264), (eur 20500, 1900), (eur 30500, 3025), (eur 50400, 3400), (eur 88200, 4200),
      (eur 150000, 4400)],
    ansio := true, basicFull := eur 3980,
    wcRate := 1200, wcMax := eur 2140, wcTaper := Schedule.ofList [(0, 0), (eur 23420, 203), (eur 71900, 121)],
    wcAge65 := eur 1200, yleThr := eur 14000, yleMx := eur 163,
    tyelR := 715, tyel53R := 865, unempR := 79, dailyR := 101, dailyLim := eur 16499, medR := 51, medExtraR := 97,
    helsinki := 530, average := 747, cbSingle := 7330, under3Months := 9 }

/-- 2023 (round 8). Laki vuoden 2023 tuloveroasteikosta 1122/2022: 0 -> 12,64 %; 19 900 -> 19 %; 29 700 -> 30,25 %;
49 000 -> 34 %; 85 800 -> 44 %. TVL [1123/2022]: 105 a § as 2024; 106 § "3 870 euron"; 125 § "12 prosenttia ...
2 030 euroa ... ylittäessä 22 000 euroa ... 2,03 prosentilla ... ylittää 70 000 euroa ... 1,21 prosentilla", raised
"200 eurolla" (60-61), "400 eurolla" (62-64), "600 eurolla" (65+) at the start of the year. Yleisradioverolaki 2 §
[L 1.12.2017/817] (in force 2018-2024): 14 000 / 163. STM 903/2022: 7,15 / 8,65; laki 891/2022: "vuonna 2023 on 1,50
prosenttia"; VN 921/2022: sairaanhoitomaksu "0,60" (other earned income "1,57"), päivärahamaksu "1,36 ... vähintään
15 703 euroa". Helsinki "5,36" (LUETTELO kuntien ja seurakuntien tuloveroprosenteista vuonna 2023, 930/2022; the 2024
list 1038/2023 gives "Helsinki 5,30"); weighted average 7,37 % (Kuntaliitto, Kuntien veroprosentit 2025, table:
"2023* 7,37"). Lapsilisä: single-parent supplement "68,30 euroa" (1226/2022); no under-3 increase. -/
def yp2023 : YP :=
  { year := 2023,
    sched := Schedule.ofList [(0, 1264), (eur 19900, 1900), (eur 29700, 3025), (eur 49000, 3400), (eur 85800, 4400)],
    ansio := true, basicFull := eur 3870,
    wcRate := 1200, wcMax := eur 2030, wcTaper := Schedule.ofList [(0, 0), (eur 22000, 203), (eur 70000, 121)],
    wcAge65 := eur 600, wcAge60 := eur 200, wcAge62 := eur 400, yleThr := eur 14000, yleMx := eur 163,
    tyelR := 715, tyel53R := 865, unempR := 150, dailyR := 136, dailyLim := eur 15703, medR := 60, medExtraR := 97,
    helsinki := 536, average := 737, cbSingle := 6830, under3Months := 0 }

/-- 2022 (round 8). Laki vuoden 2022 tuloveroasteikosta 1131/2021: "19 200 8 6 / 28 700 578 17,25 / 47 300 3 786,5
21,25 / 82 900 11 351,5 31,25" (no tax below 19 200 €). TVL as in 2022 (1132/2021 and the earlier wordings it kept):
105 a § "Kunnallisverotuksen ansiotulovähennys" [1141/2007]: 51 % / 28 %, 2 500 / 7 230, max 3 570, 4,5 % above 14 000;
106 § "Kunnallisverotuksen perusvähennys ... 3 740 euron" [1132/2021], 18 %; 125 § [1132/2021] "13 prosenttia ...
tulojen 2 500 euroa ylittävältä osalta. Vähennyksen enimmäismäärä on kuitenkin 1 930 euroa ... ylittäessä 33 000 euroa
... 1,96 prosentilla". Yleisradioverolaki 2 § [817/2017]: 14 000 / 163. STM 937/2021: 7,15 / 8,65; laki 1189/2021:
"vuonna 2022 on 1,50 prosenttia"; VN 1016/2021: sairaanhoitomaksu "0,53" (other earned income "1,50"), päivärahamaksu
"1,18 ... vähintään 15 128 euroa"; sairaanhoitomaksu on "kunnallisverotuksessa verotettavasta ansiotulosta". Helsinki
"18,00" (LUETTELO ... vuonna 2022, 1048/2021); weighted average 20,00 % (Kuntaliitto table "2022 20,00"). Lapsilisä:
single-parent supplement 63,30 € (lapsilisälaki 7 § as in 559/2022), "Lapsilisä maksetaan kaksinkertaisena vuoden 2022
joulukuulta" (983/2022): 13 monthly amounts. -/
def yp2022 : YP :=
  { year := 2022, sched := Schedule.flat 0,
    tab := [(eur 19200, 800, 600), (eur 28700, eur 578, 1725), (eur 47300, 378650, 2125), (eur 82900, 1135150, 3125)],
    split := true, ansio := true, basicFull := eur 3740,
    wcRate := 1300, wcBase := eur 2500, wcMax := eur 1930, wcTaper := Schedule.ofList [(0, 0), (eur 33000, 196)],
    wcAge65 := 0, yleThr := eur 14000, yleMx := eur 163,
    tyelR := 715, tyel53R := 865, unempR := 150, dailyR := 118, dailyLim := eur 15128, medR := 53, medExtraR := 97,
    helsinki := 1800, average := 2000, cbSingle := 6330, under3Months := 0, cbMonths := 13 }

/-- Tax from a printed scale: nothing below the first limit; else the tax at the highest limit not above the income
plus its rate on the excess (half up to the cent). -/
def tabTax (tab : List (Int × Int × Int)) (ti : Int) : Int :=
  tab.foldl (fun acc (lo, base, r) => if lo ≤ ti then base + pctOf r (ti - lo) else acc) 0

-- Y2026 (builder 2)
/-- 2026 (y2026 S3; RESEARCH_ERRATA 2026-11-22 fi pit, reviewer C3, from finland-law): Asteikkolaki 1140/2025: 0 -> 12,64 %;
22 000 -> 19 %; 32 600 -> 30,25 %; 40 100 -> 33,25 %; 52 100 -> 37,5 % (no higher band). TVL as amended by 1141/2025:
106 § perusvahennys 4 265; 125 § tyotulovahennys 18 %, max 3 430, reduced by 2 % of net earned income from 35 000 to
50 550 and not above ("Vahennyksen maara ei pienene puhtaan ansiotulon 50 550 euroa ylittavalta osalta"; finland-law
HEAD read), +1 200 from 65, +105 per minor child (doubled for a sole guardian); 124 § 4 mom elaketulon lisavero
threshold 60 000. VNA 1026/2025: sairaanhoitomaksu 1,10 % (+0,39 on other income: 1,49 %), paivarahamaksu 0,88 % from
17 255. ETK 2026: TyEL employee 7,30 % (single rate; 53-62 B), unemployment 0,89 %. Kela 2026: kansanelake 787,07 a
month -> elaketulovahennys full amount 11 080 (TVL 100 §, derived as for 2025). Helsinki 5,30 %, average 7,57 %.
Kept at 2025 values (not re-read; builder query): Yle (B, research), lapsilisa (unchanged per research), the 100 §
22 500 / 19,6 % reduction, lisavero rate 5,85 %, capital income tax. -/
def pensionDed26Full : Int := toMultiple .up 1000 (divR .up (78707 * 12 * 1173) 1000)
def pensionDed26 (p : Person) : Int :=
  if p.pension ≤ 0 then 0
  else min p.pension (pos (pensionDed26Full
    - (Schedule.ofList [(0, 0), (pensionDed26Full, 5100), (eur 22500, 1960)]).tax Rule.unitHalfUp (netEarned p))) -- TVL100 final pension cap;2026 annual full amount unchanged, read Vero9e7cb9d58701e33a.
def pensionSurtax26 (p : Person) : Int :=
  pctOf pensionSurtaxRate (pos (p.pension - pensionDed26 p - eur 60000))
def yp2026 : YP :=
  { year := 2026,
    sched := Schedule.ofList [(0, 1264), (eur 22000, 1900), (eur 32600, 3025), (eur 40100, 3325), (eur 52100, 3750)],
    ansio := false, basicFull := eur 4265,
    wcRate := 1800, wcMax := eur 3430, wcTaper := Schedule.ofList [(0, 0), (eur 35000, 200), (eur 50550, 0)],
    wcAge65 := eur 1200, yleThr := yleThreshold, yleMx := yleMax,
    tyelR := 730, tyel53R := 730, unempR := 89, dailyR := 88, dailyLim := eur 17255, medR := 110, medExtraR := 39,
    helsinki := 530, average := 757, cbSingle := childBenefitSingle, under3Months := 12 }

def ypFor (y : Nat) : Option YP := if y = 2022 then some yp2022 else if y = 2023 then some yp2023 else if y = 2024 then some yp2024
  -- Y2026 (builder 2)
  else if y = 2026 then some yp2026 else none

def tyelY (q : YP) (p : Person) : Int :=
  if p.yel || p.age < 17 || p.age ≥ 68 then 0
  else (flatContribution "TyEL" (if 53 ≤ p.age ∧ p.age ≤ 62 then q.tyel53R else q.tyelR)).amount (p.pensionWages.getD p.wages)
def unemploymentY (q : YP) (p : Person) : Int :=
  if p.yel || p.age < 18 || p.age ≥ 65 then 0 else (flatContribution "työttömyysvakuutusmaksu" q.unempR).amount (p.unemploymentWages.getD p.wages) --555/1998 section19;2025/2026 eligible assessment.
def dailyY (q : YP) (p : Person) : Int :=
  if p.age ≥ 68 then 0
  else ({ name := "päivärahamaksu", sched := Schedule.flat q.dailyR, floor := q.dailyLim,
          round := Rule.unitHalfUp } : Contribution).amount (dailyInsuranceBase p) + yelDailySupplement p -- SVL 18:13, 18:15; yearly Vero rates.
def contributionsY (q : YP) (p : Person) : Int := tyelY q p + unemploymentY q p + dailyY q p

/-- TVL 105 a § (2023-2024): 51 % of the work income between 2 500 and 7 230 €, 28 % above, at most 3 570 €, less
4,5 % of the net earned income above 14 000 €. -/
def ansioDed (q : YP) (p : Person) : Int :=
  if !q.ansio then 0 else
  let w := pos p.work
  let gross := min (eur 3570) (pctOf 5100 (pos (min w (eur 7230) - eur 2500)) + pctOf 2800 (pos (w - eur 7230)))
  pos (gross - pctOf 450 (pos (netEarned p - eur 14000)))

/-- TVL 100 [1123/2022], in force 2023-2024: "51 prosentilla" below
22 500 euros, then "15 prosentilla". Vero annual decisions 3.2.1 (2023):
"enintään 10 320 euroa"; 4.2.1 (2024): "enintään 10 920 euroa". -/
def pensionDedHistorical (q : YP) (p : Person) : Int :=
  let full := if q.year = 2023 then eur 10320 else eur 10920
  if p.pension <= 0 then 0
  else pos (min p.pension full -
    (Schedule.ofList [(0, 0), (full, 5100), (eur 22500, 1500)]).tax Rule.unitHalfUp (netEarned p))

/-- TVL 100/101, 2022 annual Vero decision 3.2.1/3.3.1:
"Valtionverotuksen ... enintään 11 190 euroa", "38 %";
"Kunnallisverotuksen ... enintään 9 500 euroa", "51 %". -/
def pensionDedFlat (full rate : Int) (p : Person) : Int :=
  if p.pension <= 0 then 0
  else pos (min p.pension full - pctOf rate (pos (netEarned p - full)))

def pensionDedY (q : YP) (p : Person) : Int :=
  if q.year = 2022 then pensionDedFlat (eur 11190) 3800 p else
  if q.year = 2023 || q.year = 2024 then pensionDedHistorical q p else if q.year = 2026 then pensionDed26 p else pensionDed p

def pensionDedMunicipalY (q : YP) (p : Person) : Int :=
  if q.year = 2022 then pensionDedFlat (eur 9500) 5100 p else pensionDedY q p

def pensionSurtaxY (q : YP) (p : Person) : Int :=
  if q.year = 2022 || q.year = 2023 || q.year = 2024 then
    pctOf pensionSurtaxRate (pos (p.pension - pensionDedY q p - pensionSurtaxThreshold))
  else if q.year = 2026 then pensionSurtax26 p else pensionSurtax p

def beforeBasicY (q : YP) (p : Person) : Int :=
  -- Y2026 (builder 2)
  pos (netEarned p - contributionsY q p - pensionDedMunicipalY q p - ansioDed q p)
def basicDedY (q : YP) (inc : Int) : Int :=
  min (pos inc) (({ full := q.basicFull, start := q.basicFull, num := 18, den := 100 } : Taper).amount inc)
def taxableY (q : YP) (p : Person) : Int := pos (beforeBasicY q p - basicDedY q (beforeBasicY q p))
def medicalY (q : YP) (p : Person) (ti : Int) : Int := pctOf q.medR ti + pctOf q.medExtraR (pos (ti - dailyBase p))
def workCreditY (q : YP) (p : Person) : Int :=
  -- `age` is the age at the end of the year: "täyttänyt N vuotta ennen verovuoden alkua" ⇔ age ≥ N + 1
  let mx := q.wcMax + (if p.age ≥ 66 then q.wcAge65 else if p.age ≥ 63 then q.wcAge62 else if p.age ≥ 61 then q.wcAge60 else 0)
    -- Y2026 (builder 2): TVL 125 § 4 mom +105 per minor child, doubled for a sole guardian
    + (if q.year = 2026 then eur 105 * p.kids * (if p.sole then 2 else 1) else 0)
  pos (min (pctOf q.wcRate (pos (p.work - q.wcBase))) mx - q.wcTaper.tax Rule.unitHalfUp (netEarned p))
def yleY (q : YP) (p : Person) : Int :=
  if p.age < 18 then 0
  else min q.yleMx (({ rate := yleRate, exempt := q.yleThr, deduct := q.yleThr, round := Rule.unitHalfUp } : Surcharge).amount (yleBase p))

def stageY (q : YP) (r : Rates) (p : Person) : Stage :=
  let ti := taxableY q p
  -- 2022: the state base has no ansiotulo- or perusvähennys (both "kunnallisverotuksen")
  let tiS := if q.split then pos (netEarned p - contributionsY q p - pensionDedY q p) else ti
  let s0 := (if q.tab.isEmpty then q.sched.tax Rule.unitHalfUp tiS else tabTax q.tab tiS)
    -- Y2026 (builder 2)
    + pensionSurtaxY q p
  let t0 : Taxes := { state := s0, municipal := municipalTax r ti, medical := medicalY q p ti,
                      church := if ti < municipalMinIncome then 0 else pctOf r.church ti }
  let w := workCreditY q p
  { netEarned := netEarned p, contributions := contributionsY q p, tyel := tyelY q p,
    unemployment := unemploymentY q p, daily := dailyY q p, pensionDed := pensionDedY q p,
    basicDed := basicDedY q (beforeBasicY q p) + ansioDed q p, taxable := tiS, stateBefore := s0,
    -- Y2026 (builder 2): the 2026 pension deduction and lisavero (two lines up too)
    pensionSurtax := pensionSurtaxY q p, workCredit := w, afterWork := applyWorkCredit t0 w,
    capitalTax := capitalTax p, yle := yleY q p }

/- PwC Finland, individual other taxes (last reviewed 24 Jun 2026): "The below-mentioned social security contribution
rates are confirmed for 2026." "Employees' pension insurance contribution is 7.30%"; "The employee's unemployment
insurance contribution is 0.89%". (PwC states one pension rate; the model's 53-62 rate is also 7,30 %.) -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Finland, 2026)
#guard yp2026.tyelR = 730 ∧ yp2026.tyel53R = 730 ∧ yp2026.unempR = 89

end FiTax26

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored rate (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (TVL 124 § 4 mom as amended by 1141/2025 (from tax year 2026): "eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 60 000 euroa", via anchor anchor_FiTax26_pensionSurtax; TVL 100 §: the state pension deduction is nil at these incomes): pension 60 000 / 100 000 euro, age 70
#guard FiTax26.pensionSurtax26 { age := 70, pension := 6000000 } == 0
#guard FiTax26.pensionSurtax26 { age := 70, pension := 10000000 } == 234000
-- B5 statute tests: end
-- O3C 2026 contribution tests (cents; expected values by hand from the anchored 2026 rates, anchor_FiTax26_yp2026_contributions_a25, Vero social-insurance contributions 2026)
-- provenance: statute (Vero 2026 "Työntekijän työeläkevakuutusmaksu 7,30 %", TyEL 395/2006 17-67-vuotiaat): 45 678,91 × 7,30 % = 3 334,560 → 333456; age 16 and 68 → 0; 53-62 also 7,30 % in 2026
#guard FiTax26.tyelY FiTax26.yp2026 { age := 40, wages := 4567891 } == 333456
#guard FiTax26.tyelY FiTax26.yp2026 { age := 55, wages := 4567891 } == 333456
#guard FiTax26.tyelY FiTax26.yp2026 { age := 17, wages := 4567891 } == 333456
#guard FiTax26.tyelY FiTax26.yp2026 { age := 16, wages := 4567891 } == 0
#guard FiTax26.tyelY FiTax26.yp2026 { age := 68, wages := 4567891 } == 0
-- provenance: statute (Vero 2026 "Työntekijän työttömyysvakuutusmaksu 0,89 %", 555/1998 19 § 18-64-vuotiaat): 45 678,91 × 0,89 % = 406,542 → 40654; age 17 and 65 → 0
#guard FiTax26.unemploymentY FiTax26.yp2026 { age := 40, wages := 4567891 } == 40654
#guard FiTax26.unemploymentY FiTax26.yp2026 { age := 17, wages := 4567891 } == 0
#guard FiTax26.unemploymentY FiTax26.yp2026 { age := 65, wages := 4567891 } == 0
-- provenance: statute (Vero 2026 "Vakuutetun päivärahamaksu 0,88 %", "17 255 euroa tai enemmän"; SVL 18:15): 17 255,00 × 0,88 % = 151,844 → 15184; 17 254,99 → 0; 45 678,91 × 0,88 % = 401,974 → 40197; age 68 → 0
#guard FiTax26.dailyY FiTax26.yp2026 { age := 40, wages := 1725500 } == 15184
#guard FiTax26.dailyY FiTax26.yp2026 { age := 40, wages := 1725499 } == 0
#guard FiTax26.dailyY FiTax26.yp2026 { age := 40, wages := 4567891 } == 40197
#guard FiTax26.dailyY FiTax26.yp2026 { age := 68, wages := 4567891 } == 0
-- provenance: statute (VNA 1026/2025 "vuonna 2026 perittävä yrittäjän lisärahoitusosuus on 0,23 prosenttia"; Vero 2025 table 0,20 %; SVL 18:13): 30 000 × 0,23 % = 69,00 → 6900; 2025: 30 000 × 0,20 % = 60,00 → 6000; age 17 and 68 → 0
#guard FiTax26.yelDailySupplement { yel := true, age := 40, yelWorkIncome := some 3000000, yelYear := 2026 } == 6900
#guard FiTax26.yelDailySupplement { yel := true, age := 40, yelWorkIncome := some 3000000, yelYear := 2025 } == 6000
#guard FiTax26.yelDailySupplement { yel := true, age := 17, yelWorkIncome := some 3000000, yelYear := 2026 } == 0
#guard FiTax26.yelDailySupplement { yel := true, age := 68, yelWorkIncome := some 3000000, yelYear := 2026 } == 0
-- provenance: statute (TVL 131 § 1 mom 728/2004: "korotettava 400 eurolla, jos ... alaikäinen lapsi, ja 800 eurolla, jos ... kaksi tai useampia"): 0 / 1 / 2 / 3 minors → 0 / 400 / 800 / 800 euro
#guard FiTax26.deficitChildInc 0 == 0
#guard FiTax26.deficitChildInc 1 == 40000
#guard FiTax26.deficitChildInc 2 == 80000
#guard FiTax26.deficitChildInc 3 == 80000
-- provenance: statute (TVL 33 a § 1 mom: "Julkisesti noteeratusta yhtiöstä saadusta osingosta 85 prosenttia on pääomatuloa"): 12 345,67 × 85 % = 10 493,8195 → 1049382
#guard FiTax26.pctOf FiTax26.listedDividendTaxable 1234567 == 1049382
