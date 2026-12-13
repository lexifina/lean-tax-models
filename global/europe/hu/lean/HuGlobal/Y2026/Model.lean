import HuGlobal.Model
import HuGlobal.Y2026.Consumption
import HuGlobal.Y2026.Other
import HuGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import HuGlobal.ChargeIds

/-!
# Hungary: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/hu.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/hu_cfg.json`.

| 2025 family | 2026 |
|---|---|
| ÁFA | changed 1.9.2026: 3/B medicines 0 % (A, jogtar) | Y2026/Consumption.lean |
| alcohol excise | changed (B, TEDB) | Y2026/Consumption.lean |
| tobacco, fuel excise | C | |
| CIT | unchanged (B) | |
| PIT, others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace HuGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((HuGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && (ch.isId HuGlobal.ChargeIds.ExciseDutyOnCigarettes)).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Társasági adó" =>
    .same "Tao. 19. §: 9 % (TEDB CIT situation 2026, research hu.json, secondary B; net.jogtar.hu text current at 2026-11 read by the 2025 model)"
  | "5111 Általános forgalmi adó" => .replace (HuGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "5200 Gépjárműadó (pass 11)" => .replace HuGlobal.Y2026.Other.gjtFamilies
  | "5200 Cégautóadó" => .replace HuGlobal.Y2026.Other.cegFamilies
  | "1100 Árfolyamnyereség adója" =>
    .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with event := (if ch.event == "disposals 2025" then "disposals 2026" else ch.event), statute := ch.statute ++ "; 2026: Szja tv. 8. § (1) 15 %, 67. § (1) untouched in 2025-26 (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read; errata reviewer L3 hu 0, A)" } })
  | "1200 Személyi jövedelemadó (külföldi magánszemély: osztalék, kamat) (pass 9)" =>
    .same "Szja tv. 8. § (1) 15 %, 65. § (1), 66. § (1) untouched in 2025-26 (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read; errata reviewer L3 hu 6, A)"
  | "4400 Visszterhes vagyonátruházási illeték (ingatlan)" =>
    .same "Itv. 19. § (1) 4 % to HUF 1 billion, 2 % above, at most HUF 200 million (set by 2023. évi XXXIX. tv.) untouched (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read; errata reviewer L3 hu 10, A)"
  | "2200/3000 employer contributions" =>
    .same "Szocho tv. 2. § (1) 13 % (set by 2021: CXXXI. tv.); NAV booklet 49 (2026-01-16) the same (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read; errata reviewer L3 hu 12, A)"
  | "4300 Öröklési illeték" =>
    .same "Itv. 12. § (1) 18 %, 16. § (1) i), j) exemptions untouched (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read; errata reviewer L3 hu 14, A)"
  | "1200 Forrásadó (társaságok) (pass 8)" =>
    .same "Tao. as in force on 23.11.2026 (NJT; footnotes cite 2025. évi LIV, LXXXIII, LXXXIV, CXXXVI and 2026. évi XLIX. törvény) has no forrásadó (the word does not occur) and still makes a foreign person a taxpayer only through a belföldi telephely, a sportfióktelep or the disposal of shares in an ingat ... (Reviewer R7; builder B8, B)"
  | "6000 Helyi iparűzési adó" =>
    .same "Htv. 39-40. §: base rules and the 2 % ceiling unchanged for 2026 (PwC Hungary, corporate other taxes, and BKIK, read 1 Dec 2026, secondary B); Budapest 2 %"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Szja tv. 2026.X.1 version (jogtar, A): § 8 (1) 15 %, § 29/A (2) 133 340 / 266 660 / 440 000 all year (NAV prints 133 330), § 29/C 33 335; 426/2025. Korm. r. minimálbér 322 800 / garantált 373 200 (A); NAV: under-25 cap 715 765 (A), under-30 mothers uncapped (A), mothers of three all year (B); derived personal 107 600, szocho minimum 363 150 / 419 850, átalány free and capital ceiling (B); 1.x copy HuGlobal/Y2026/Pit (build/b2/hu_patch26.py), copy check diff=0, 11 guards; TB 18,5 %, szocho 13 %, családi pótlék kept at 2025 (C, flagged); mothers of two under 40 not modelled (C)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are no net wealth/worth taxes in Hungary\" (PwC 1.7.2026). (builder B13)" }],
    notes := ["Hungary 2026: kernel 2.10.0 dated model; family statuses in HuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => HuGlobal.Other.lbtNotes g ++ HuGlobal.Y2026.Consumption.unsupported args g ++ HuGlobal.Corporate.unsupported args g ++ HuGlobal.Y2026.Other.notes26 g ++ HuGlobal.Capital.unsupported args g ++ HuGlobal.Wealth.unsupported args g ++ HuGlobal.Social.unsupported args g ++ HuGlobal.Cover.kataSupplementalUnsupported g ++ HuGlobal.Cover.kataFullTimeUnsupported g ++ HuGlobal.Cover.kataCompanyUnsupported g ++ (if (g.household.adults.zip (List.range g.household.adults.length)).any
        (fun (a, i) => HuTax26.flatRateOverLimit g.household (HuTax26.rawAdult g.household i) a.selfEmployment) then
      ["flat-rate eligibility ends at the statutory receipts limit; stated gross receipts require booked withdrawal for ordinary PIT, while income that itself exceeds the limit is treated as ordinary personal income; other business profit, dividend and part-year minimum contributions without month-level dates remain unmodelled"] else []) }

def modelBase26 : GlobalModel := HuGlobal.Cover.wrapModel 2026 (HuGlobal.model0.forYear plan)

/-- Építményadó, the municipal building tax (2 Dec 2026). A helyi adókról szóló 1990. évi C. törvény (Htv.) lets
each municipality levy the tax and fix its amount; in Budapest the districts decide (budapest.hu, «Fővárosi
adóügyek», read 2 Dec 2026). The Act's ceilings (Htv. 11-16. §) were not readable on njt.hu on 2 Dec 2026. As an
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
example of a district's rules, Budapest I. kerület Budavári Önkormányzat (budavar.hu, «Adózási ügyek», decree
23/2015. (XI.19.)): «Az építményadó alapja az építmény m2-ben számított hasznos alapterülete»; exempt: «a
lakcímnyilvántartásban bejegyzett lakóhellyel vagy tartózkodási hellyel rendelkező ... magánszemély életvitelszerű
lakhatás céljára használt lakása»; from 1 January 2026 2100 Ft/m2 to 300 m2 and 2000 Ft/m2 for a private person's
dwelling not lived in. The amount per square metre is therefore an input without a default:
`localRates.propertyTax` (forints per square metre of useful floor area; on the line, in the household or on the
asset; 0 where the municipality exempts the home or levies no building tax), applied to the asset's `areaM2`.
Without either nothing is booked and the line is listed. A municipality that taxes the adjusted market value
instead is not modelled. -/
def epitmenyado : LocalTax :=
  { key := "propertyTax", name := "Építményadó (hasznos alapterület)", base := .area [.home, .realEstate],
    unit := .perUnit,
    statute := "1990. évi C. törvény (Htv.) 11-16. §: municipal building tax per square metre of useful floor area, amount fixed by the municipality" }

def epitmenyado26 : Family := epitmenyado.family

/-- Regisztrációs adó on passenger cars, 2026: 2003. évi CX. törvény §§ 1, 3, 8 (5) and Melléklet I. 1 and II. (njt.hu,
read 3 Dec 2026), with the 2026 unit of the opening text of Part I valorised under § 8 (5) to 47 000 Ft (NAV, «Regisztrációs
adó – 2026. január 1-jétől változnak az adótételek», published 27 Oct 2025): tax = unit x the multiplier of the engine
power category (0-80, 81-100, 101-120, 121-140, 141-180, 181-250, over 250 kW: 1, 1.5, 2, 3, 4, 6, 9) x the column factor
(environmental class over 14 and first registered after 31 Dec 2020, or a hybrid: 1; over 14 registered earlier: 1.5;
12-14: 6; 9-11: 12; 8 or below: 24), reduced by Part II for the commenced months since first registration (0 for a car
new in Hungary); electric and zero-emission cars (5E, 5Z): 0. Read from `assets[]` vehicles of `vehicleKind` car with
`engineKw`, `fuel`, `firstRegYear` and `euroClass` euro6 (else `huEnvClass`): a car first registered in the line's year
is taken as placed into circulation new in Hungary that year; an older car only with `huFirstRegistrationInHungary` true
and `ageMonths`. -/
def regadoReduction (m : Int) : Int :=
  if m ≤ 0 then 0 else if m ≤ 2 then 3 else if m ≤ 4 then 8 else if m ≤ 6 then 13 else if m ≤ 12 then 18
  else if m ≤ 18 then 23 else if m ≤ 24 then 28 else if m ≤ 30 then 33 else if m ≤ 36 then 38 else if m ≤ 48 then 45
  else if m ≤ 60 then 53 else if m ≤ 72 then 59 else if m ≤ 84 then 65 else if m ≤ 96 then 70 else if m ≤ 108 then 74
  else if m ≤ 120 then 78 else if m ≤ 132 then 81 else if m ≤ 144 then 84 else if m ≤ 156 then 86 else if m ≤ 168 then 88 else 90

/-- multiplier of Part I.1 column 1 in halves, by engine power -/
def regadoHalves (kw : Int) : Int :=
  if kw ≤ 80 then 2 else if kw ≤ 100 then 3 else if kw ≤ 120 then 4 else if kw ≤ 140 then 6
  else if kw ≤ 180 then 8 else if kw ≤ 250 then 12 else 18

/-- 2003. évi CX. tv. Melléklet I. 2. (motorkerékpárok): multiplier by engine power (kW). -/
def regadoMotoMult (kw : Int) : Int :=
  if kw ≤ 10 then 1 else if kw ≤ 40 then 2 else if kw ≤ 70 then 4 else 5

def regado26 : Family :=
  { name := "5200 Regisztrációs adó (személygépkocsi és motorkerékpár)", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      ((TaxKernel.K.«assets».arr g.raw).toList.zipIdx).filterMap fun (j, i) =>
        if TaxKernel.K.«kind».str j != "vehicle" then none else
        let vk := (TaxKernel.K.«vehicleKind».str j).toLower
        let isCar := vk == "car" || vk == ""
        let isMoto := vk == "motorcycle"
        if !(isCar || isMoto) then none else
        let fr := TaxKernel.K.«firstRegYear».int j
        let newHere := fr == (g.year : Int) && TaxKernel.K.«huFirstRegistrationInHungary».bool j true
        let usedImport := fr < (g.year : Int) && TaxKernel.K.«huFirstRegistrationInHungary».bool j
        if !(newHere || usedImport) then none else
        let fuel := (TaxKernel.K.«fuel».str j).toLower
        let kw := TaxKernel.K.«engineKw».int j
        if kw <= 0 then none else
        let months := if newHere then 0 else TaxKernel.K.«ageMonths».int j ((g.year - fr) * 12)
        if isMoto then
          if fuel == "electric" then
            some (flatCharge .useOfGoods "Regisztrációs adó (elektromos motorkerékpár)" 0 (event := s!"asset {i + 1}") (level := .central)
              (statute := "2003. évi CX. tv. Melléklet I. 2. 6. kategória: 0"))
          else
            let base := 47000 * regadoMotoMult kw
            let due := base * (100 - regadoReduction months) / 100
            some (flatCharge .useOfGoods "Regisztrációs adó (motorkerékpár)" due (event := s!"asset {i + 1}") (level := .central) (base := base)
              (statute := "2003. évi CX. tv. §§ 1, 3, 8 (5), Melléklet I. 2 and II.; 2026 unit 47 000 Ft (NAV, 27 Oct 2025)"))
        else
        let env := if (TaxKernel.K.«euroClass».str j).toLower == "euro6" then 15 else TaxKernel.K.«huEnvClass».int j
        let hybrid := fuel == "hybrid" || fuel == "phev" || fuel == "pluginhybrid"
        if fuel == "electric" then some (flatCharge .useOfGoods "Regisztrációs adó (környezetkímélő gépkocsi)" 0 (event := s!"asset {i + 1}") (level := .central)
          (statute := "2003. évi CX. tv. Melléklet I. 1. 8. kategória: 0")) else
        if env <= 0 && !hybrid then none else
        -- column factor in tenths
        let col : Int := if hybrid || (env > 14 && fr > 2020) then 10 else if env > 14 then 15
          else if env ≥ 12 then 60 else if env ≥ 9 then 120 else 240
        let base := 47000 * regadoHalves kw * col / 20
        let due := base * (100 - regadoReduction months) / 100
        some (flatCharge .useOfGoods "Regisztrációs adó (személygépkocsi)" due (event := s!"asset {i + 1}") (level := .central) (base := base)
          (statute := "2003. évi CX. tv. §§ 1, 3, 8 (5), Melléklet I. 1 and II.; 2026 unit 47 000 Ft (NAV, 27 Oct 2025)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 47000 * regadoHalves 251 * 10 / 20 == 423000 && 47000 * regadoHalves 250 * 10 / 20 == 282000
#guard 47000 * regadoMotoMult 5 == 47000 && 47000 * regadoMotoMult 40 == 94000 && 47000 * regadoMotoMult 70 == 188000 && 47000 * regadoMotoMult 71 == 235000
#guard 47000 * regadoMotoMult 55 * (100 - regadoReduction 120) / 100 == 41360 && 47000 * regadoMotoMult 55 * (100 - regadoReduction 12) / 100 == 154160 && 47000 * regadoMotoMult 55 * (100 - regadoReduction 48) / 100 == 103400

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [epitmenyado26, regado26],
    unsupported := fun args g => modelBase26.unsupported args g ++ epitmenyado.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (HuGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1100 Árfolyamnyereség adója"].all fun n => (HuGlobal.model0.families.filter (·.name == n)).length == 1
end HuGlobal.Y2026

namespace HuGlobal
open TaxKernel TaxKernel.Global

/-- Hungary with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end HuGlobal
