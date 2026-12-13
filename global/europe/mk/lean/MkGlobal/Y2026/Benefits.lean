import TaxKernel.Global2.Benefits
import MkGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# North Macedonia 2026: Детски додаток (Child Allowance)

## Statutory basis (Eight Checks)
- **Statute**: Закон за заштита на децата (consolidated text Nov 2022, Сл. весник на РМ 23/13..198/18 &
  Сл. весник на РСМ 104/19..236/22; only 2025 amendments SV 17/2025 and SV 132/2025 do not modify Детски додаток).
  Official held copy URL: `https://portal.mdt.gov.mk/post-body-files/regulativa-od-oblasta-na-zastitata-na-decata-file-Hw9H.pdf`
  (sha256 `0c2028797d95e30ef35dc94feeac51d42ad94e4d16dacfb06572ce2eb22a5534`).
  Confirmed current on Ministry of Social Policy, Demography and Youth (`https://www.mtsp.gov.mk/mk-MK/socijalna-i-detska-zastita/prava-od-zastitata-na-decata`,
  fetched 2026-12, sha256 `c223fd3d`).
- **Implementing rule**: Правилник за поблиските услови за остварување на правото на детски додаток...
  (Сл. весник на РСМ 109/19 of 28.5.2019, amended by Сл. весник на РСМ 234/20 of 29.9.2020 чл. 1).
- **Indexation source**: State Statistical Office (ДЗС) MakStat API, annual CPI index (`prior year = 100`),
  `https://makstat.stat.gov.mk/PXWeb/api/v1/en/MakStat/Ceni/IndeksTrosZivot/TrosociZivot/126_CeniTr_mk_INDTROD02_ml2018.px`
  (2019: 100.8, 2020: 101.2, 2021: 103.2, 2022: 114.2, 2023: 109.4, 2024: 103.5, 2025: 104.1).
- **Tax year in force**: 2026 only (wired exclusively into `MkGlobal.Y2026.model`; 2025 unchanged).
- **PIT exemption**: Закон за данокот на личен доход (ЗДЛД, Сл. весник на РМ 241/18) чл. 12(1) 4):
  «паричен надоместок по основ на социјална и детска заштита» — booked in `benefits`, excluded from PIT base.

## Operative provisions (original Macedonian text)
- **Член 21**: «Детски додаток е право на детето и се обезбедува како паричен надоместок за покривање на дел од
  трошоците во подигање и развој на детето.»
- **Член 22(1), (4)**: permanent residence in North Macedonia (`со постојано место на живеење во Република Северна
  Македонија`).
- **Член 23 & Правилник чл. 4(4) (amended SV 234/2020 чл. 1)**: «доколку домаќинството не поседува имот и имотни
  права од кои може да се издржува» — disqualifying assets: another residential property (`Друга семејна куќа или
  стан во која не живее`), dwelling under construction, business premises (`Деловен простор`), savings above 70,000
  MKD (`Заштеди/штеден влог во вредност над 70.000 денари`), securities (`Хартии од вредност`).
- **Член 25**: «Правото на детски додаток се обезбедува на дете до наполнување на 18 години живот.»
- **Член 27(1)–(2)**: «Право на детски додаток има дете во семејство чии вкупни просечни месечни приходи ... по сите
  основи на сите членови во домаќинството се во висина до прагот за пристап на правото на детски додаток, кој е
  поставен на 6.800 денари, а кој се зголемува за секој член на домакинството за коефициент од еквивалентната скала,
  а најмногу за вкупно осум члена во домаќинството, и тоа за: вториот член за коефициент од 0,5, третиот член за
  коефициент од 0,4, четвртиот член за коефициент од 0,4, петтиот член за коефициент од 0,2, шестиот член за
  коефициент од 0,1, седмиот член за коефициент од 0,1 и осмиот член за коефициент од 0,1. (2) Еквивалентната скала
  од став (1) на овој член се зголемува дополнително за коефициент од 1,2 за самохран родител.»
- **Член 31(2)–(6)**:
  - (2) «Доколку во семејството има дете на училишна возраст согласно закон, висината на детскиот додаток за едно дете
    изнесува 1.000 денари месечно, а за две и повеќе деца во семејството изнесува 1.600 денари месечно за сите деца.»
  - (3) «Дококу во семејството има дете кое не е на училишна возраст согласно закон, висината на детскиот додаток за
    едно дете изнесува 1.200 денари месечно, а за две и повеќе изнесува 1.900 денари месечно за сите деца.»
  - (4) «Доколку во семејството има две и повеќе деца, кои не се сите на училишна возраст, висината на детскиот
    додаток за сите деца изнесува 1.600 денари месечно.»
  - (5)–(6) Indexed every January by prior-year DZS CPI (`порастот на трошоците на живот за претходната година
    објавени од Државниот завод за статистика во јануари за тековната година`), non-decreasing.

## Conditions coverage
- Child age `< 18` (чл. 25) and preschool `< 6` vs school-age `6..17` (чл. 54, 57(2), 62, 76, 79, 127): **modelled**.
- Household equivalence scale up to 8 members (чл. 27(1)) and `+1.2` single-parent coefficient (чл. 27(2)): **modelled**.
- Household net income `≤` annualised threshold (чл. 27(1), Правилник чл. 4(3)): **modelled** (annual net income
  divided evenly across 12 months; 3-month rolling window not in `CanonGlobal`).
- Disqualifying assets (чл. 23, Правилник чл. 4(4)): **modelled** (`.realEstate`, `.land`, `.business`,
  `.listedShares`, `.unlistedShares`, `.bonds` with positive statutory value; `.deposits` sum `> 70,000` MKD;
  `.home` exempt).
- MK residence (чл. 22): **input flag** (defaults to resident unless input marks `resident: false`,
  `taxResident: false`, or `nonResident: true`).
- Institutionalised / incarcerated / domestic-violence exclusions (чл. 27(3)–(4)): **not modelled** (not in schema).
- Note: `Родителски додаток за дете` (чл. 38–39: mother's 3rd biological live birth, 3-yr continuous citizenship,
  prenatal care & vaccinations) and `Додаток за образование` (чл. 39-б: verified regular school enrollment & 85%
  quarterly attendance) are intentionally not modelled because their statutory conditions are absent from `CanonGlobal`.
-/

namespace MkGlobal.Y2026.Benefits
open Lean TaxKernel TaxKernel.Global

/-- Cumulative DZS annual CPI numerator for 2019–2025 (each index in tenths of a percent, prior year = 100):
2019: 100.8, 2020: 101.2, 2021: 103.2, 2022: 114.2, 2023: 109.4, 2024: 103.5, 2025: 104.1. -/
def cpiNum : Int := 1008 * 1012 * 1032 * 1142 * 1094 * 1035 * 1041

/-- Cumulative DZS annual CPI denominator (`1000^7`). -/
def cpiDen : Int := 1000 ^ 7

/-- Statutory 2019 monthly base amount indexed to January 2026 by DZS annual CPI (чл. 31(5)–(6)). -/
def monthlyIndexed (base : Int) : Int := divR .halfUp (base * cpiNum) cpiDen

/-- Equivalence scale in tenths of the MKD 6,800 monthly base (чл. 27(1)–(2)), capped at 8 household members,
plus `+1.2` (`+12` tenths) for a single parent (`!c.married && c.adults.length == 1`). -/
def scaleTenths (c : HouseholdLine) : Int :=
  let members := c.adults.length + c.children.length
  let base : Int := match members with
    | 0 => 0
    | 1 => 10
    | 2 => 15
    | 3 => 19
    | 4 => 23
    | 5 => 25
    | 6 => 26
    | 7 => 27
    | _ => 28
  let singleParent : Int := if !c.married && c.adults.length == 1 then 12 else 0
  base + singleParent

/-- Annualised household net income threshold in MKD (`12 * 6,800 * scale = 8,160 * scaleTenths`, чл. 27(1)–(2)). -/
def annualThreshold (c : HouseholdLine) : Int := 8160 * scaleTenths c

/-- Disqualifying assets check (чл. 23; Правилник чл. 4(4), amended SV 234/2020 чл. 1):
second real estate, land, business premises, securities (`listedShares`, `unlistedShares`, `bonds`) with positive
value, or total `deposits` exceeding 70,000 MKD. Main home (`.home`) is exempt. -/
def hasDisqualifyingAssets (g : CanonGlobal) : Bool :=
  let hasForbidden := g.assets.any fun a =>
    a.statutoryValue > 0 && match a.kind with
      | .realEstate | .land | .business | .listedShares | .unlistedShares | .bonds => true
      | _ => false
  let depositsTotal := isum ((g.assets.filter (·.kind == .deposits)).map fun a => pos a.statutoryValue)
  hasForbidden || depositsTotal > 70000

private def isExplicitNonResidentObj (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«nonResident».name with
  | .ok (.bool true) => true
  | _ =>
    match j.getObjVal? TaxKernel.K.«resident».name with
    | .ok (.bool false) => true
    | _ =>
      match j.getObjVal? TaxKernel.K.«taxResident».name with
      | .ok (.bool false) => true
      | _ => false

/-- MK residence check (чл. 22): resident by default unless the input explicitly marks non-residence. -/
def isResident (g : CanonGlobal) : Bool :=
  if isExplicitNonResidentObj g.raw then false
  else
    let adultsJson := (TaxKernel.K.«adults».arr g.raw).toList
    if adultsJson.isEmpty then true
    else !(adultsJson.all isExplicitNonResidentObj)

/-- Annual net household income for the чл. 27(1) / Правилник чл. 4(3) means test:
1.x household aggregates (plus `.dividend` and `.rent` records folded by `MkGlobal.MF`) less 2026 PIT and employee
social contributions (`MkTax26.out`), plus other `g.incomes` records net of withheld tax and non-exempt disposal gains
net of 10% PIT. -/
def householdNetIncome (g : CanonGlobal) : Int :=
  let c := g.household
  let extraDiv := isum ((g.incomes.filter (·.kind == .dividend)).map fun i => pos i.amount)
  let extraRent := isum ((g.incomes.filter (·.kind == .rent)).map fun i => pos i.amount)
  let cFolded : HouseholdLine := { c with dividends := c.dividends + extraDiv, rentalIncome := c.rentalIncome + extraRent }
  let o := MkTax26.out cFolded
  let grossFolded : Int :=
    isum (cFolded.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension) +
    pos cFolded.interest + pos cFolded.dividends + pos cFolded.capitalGains + pos cFolded.rentalIncome
  let netFolded := pos (grossFolded - o.incomeTax - o.employeeSocial)
  let otherIncomes := isum ((g.incomes.filter fun i => i.kind != .dividend && i.kind != .rent).map fun i =>
    pos (pos i.amount - pos i.withheld))
  let disposalGains := isum (g.disposals.map fun d =>
    if d.mainHome && d.kind == .home then 0
    else
      let gain := pos (d.proceeds - d.cost - d.costs)
      gain - divR .halfUp (gain * 1000) 10000)
  netFolded + otherIncomes + disposalGains

/-- Annual Детски додаток amount in MKD for 2026, or `none` if ineligible (чл. 21–31). -/
def annualAmount (g : CanonGlobal) : Option Int :=
  if g.entity != .household || g.companyOnly then none
  else
    let c := g.household
    let eligChildren := c.children.filter (·.age < 18)
    if eligChildren.isEmpty then none
    else if !isResident g || hasDisqualifyingAssets g then none
    else if householdNetIncome g > annualThreshold c then none
    else
      let allPreschool := eligChildren.all (·.age < 6)
      let baseMonthly : Int :=
        if eligChildren.length == 1 then
          if allPreschool then 1200 else 1000
        else
          if allPreschool then 1900 else 1600
      some (12 * monthlyIndexed baseMonthly)

def detskiDodatokRule : BenefitRule :=
  { name := "Детски додаток (Child Allowance)",
    statute := "Закон за заштита на децата чл. 21–31 (Сл. весник 23/13..236/22); Правилник чл. 4 (Сл. весник 109/19, 234/20); DZS CPI 2019–2025",
    amount := annualAmount }

/-! ## Verification guards -/

-- Indexed monthly and annual amounts for 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyIndexed 1000 == 1417
#guard monthlyIndexed 1200 == 1700
#guard monthlyIndexed 1600 == 2267
#guard monthlyIndexed 1900 == 2692

-- Equivalence-scale annual thresholds (чл. 27(1)-(2))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualThreshold { id := "t", adults := [{}], married := false, children := [{ age := 8 }] } == 220320
#guard annualThreshold { id := "t", adults := [{}], married := false, children := [{ age := 4 }, { age := 8 }, { age := 12 }] } == 285600
#guard annualThreshold { id := "t", adults := [{}, {}], married := true, children := [{ age := 8 }] } == 155040
#guard annualThreshold { id := "t", adults := [{}, {}], married := true, children := [{ age := 4 }, { age := 8 }, { age := 12 }] } == 204000

-- 0 children -> none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "h0", household := { id := "h0", adults := [{ wages := 60000 }], children := [] } } == none
-- 1 school-age child (age 8), single parent, low wage -> 17,004 MKD/yr
#guard annualAmount { id := "h1s", household := { id := "h1s", adults := [{ wages := 60000 }], children := [{ age := 8 }] } } == some 17004
-- 1 preschool child (age 3), single parent, low wage -> 20,400 MKD/yr
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "h1p", household := { id := "h1p", adults := [{ wages := 60000 }], children := [{ age := 3 }] } } == some 20400
-- 2+ mixed children (4, 8, 12), single parent, low wage -> 27,204 MKD/yr
#guard annualAmount { id := "h3m", household := { id := "h3m", adults := [{ wages := 60000 }], children := [{ age := 4 }, { age := 8 }, { age := 12 }] } } == some 27204
-- 2+ all preschool children (2, 4), single parent, low wage -> 32,304 MKD/yr
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "h2p", household := { id := "h2p", adults := [{ wages := 60000 }], children := [{ age := 2 }, { age := 4 }] } } == some 32304
-- Child age 18 excluded (чл. 25)
#guard annualAmount { id := "h18", household := { id := "h18", adults := [{ wages := 60000 }], children := [{ age := 18 }] } } == none
-- High income couple + 3 children (wages 600,000 -> net 391,118 > 204,000) -> none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "hhi", household := { id := "hhi", adults := [{ wages := 600000 }, {}], married := true, children := [{ age := 4 }, { age := 8 }, { age := 12 }] } } == none
-- Exact boundary on interest income (0 tax): couple + 1 child threshold = 155,040
#guard annualAmount { id := "hb1", household := { id := "hb1", adults := [{}, {}], married := true, interest := 155040, children := [{ age := 8 }] } } == some 17004
#guard annualAmount { id := "hb2", household := { id := "hb2", adults := [{}, {}], married := true, interest := 155041, children := [{ age := 8 }] } } == none
-- Assets test: main home allowed, deposits 70,000 allowed, deposits 70,001 & realEstate & listedShares disqualified
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "ha1", household := { id := "ha1", adults := [{ wages := 60000 }], children := [{ age := 8 }] }, assets := [{ kind := .home, value := 3000000 }, { kind := .deposits, value := 70000 }] } == some 17004
#guard annualAmount { id := "ha2", household := { id := "ha2", adults := [{ wages := 60000 }], children := [{ age := 8 }] }, assets := [{ kind := .deposits, value := 70001 }] } == none
#guard annualAmount { id := "ha3", household := { id := "ha3", adults := [{ wages := 60000 }], children := [{ age := 8 }] }, assets := [{ kind := .realEstate, value := 1000000 }] } == none
#guard annualAmount { id := "ha4", household := { id := "ha4", adults := [{ wages := 60000 }], children := [{ age := 8 }] }, assets := [{ kind := .listedShares, value := 50000 }] } == none
-- Non-resident disqualified (чл. 22)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAmount { id := "hnr", household := { id := "hnr", adults := [{ wages := 60000 }], children := [{ age := 8 }] }, raw := Json.mkObj [("nonResident", Json.bool true)] } == none

end MkGlobal.Y2026.Benefits
