import SkGlobal.Y2026.Pit.Household
import TaxKernel.Keys

-- Copied from the vendored 1.x `SkTax/Country.lean` by y2026/tools/pit_copy.py (namespace SkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# `sktax`: the contract (canonical household in, one output line out)

Amounts in the contract are whole euros; the model computes in cents and reports euros rounded by § 47 (and the cent
values in `detail`). Slovak-only optional input fields:
* per adult social: `skSocialHistory` object (2025/2026, ZSP461/2003§139(2)):
  `earlierProfit` is the adjusted pre-contribution base of year−2; `priorProfit` and
  `priorReceipts` are the adjusted pre-contribution base and actual receipts of year−1, inEUR;
  `insuredJanuary` is actual compulsory insurance at year start; `extendedReturn` (defaultfalse)
  states the extended filing deadline. Ordinary adult proprietor active throughout the year,
  no interruptions or pension/disability exception; wages retain the even-month profile.
  Incomplete history gives an explicitly disclosed steady-income estimate.
* per adult: `skReceipts` (§ 6 ods. 1, 2 receipts, €), `skExpenses` (actual expenses, €; without it the § 6 ods. 10
  paušálne výdavky 60 % up to 20 000 € are used); without `skReceipts`, `selfEmployment` is the profit before
  contributions and also stands for the receipts; `skDds` (§ 11 ods. 8 contributions);
* per adult health: `skHealthAllowanceExcludedDays` (§13a(3), actual non-eligible days) and
  `skHealthMinimumExcludedDays` (§13b(2), actual exempt/non-employment days), both default 0
  in the ordinary full-year employee profile, clamped to 0-365 (366 in2024) for2022-2026;
* per adult duration: `skEmploymentDaysByMonth` (twelve actual monthly covered-day counts,
  January through December, §11(3)/§13(11)(a), 2025/2026). Absent: the ordinary full-year employment profile;
  full-year SZČO registration and no state-payer/disability status are the supported duration profile.
* per child: `skBirthMonth` (1–12), `skFromMonth` (1–12, e.g. the month of birth), `skStudent` (bool, for the prídavok),
  `skSchoolEntry` (bool: the child first starts the first grade this year, ZPD § 8 ods. 1 písm. b): +110 €);
* per household: `skSpouseEligible` (bool: full-year qualification under §11(4)(a); default: married with
  ordinary care of a child under 3 present from January; other qualifying statuses require this input),
  `skBonusBy` (0/1: the adult claiming the bonus; default the better one), `skDivProfitYear` (the profit year a
  dividend is paid from: actual assessment-period start year; absent period uses ordinary§43(1)(a)7 %; supplied2024 →10 %, supplied2017-2023 or ≥2025 →7 %, §52zzz(4)/§52zzzb(5); pre2017 classes not assessed), `skGainsExempt` (bool: listed securities
  held over a year, § 9 ods. 1 písm. k)).
Options: `--statute-taper` applies § 33 ods. 8 and 11 as worded on 1. 1. 2025 (the ods. 11 reduction on the claimant's
own base even when ods. 8 pooling is used); `--eurostat` (convention, Eurostat earn_net ESMS 3.4: "Income tax and social
security contributions parameters refer to the beginning of the fiscal year, i.e. changes occurring later during the year
are ignored"): § 33 ods. 8 and 11 as in force on 1. 1. 2025 (`zdp595_20250101`; the "navýšený základ dane" wording
appears only from the 15. 3. 2025 version), i.e. the same reading as `--statute-taper`; no other mid-year change of a
§ 11/§ 15/§ 33 parameter was found in the dated ZDP versions held (20250315, 20250401, 20250701, 20251201); ZSP/ZZP
mid-year versions are not held. Family allowance: the prídavok (ZPD § 8 ods. 1) is 60 € for every age 6-11 (no age
variation); the 110 € increase depends on the first school start, an event, not an age, so it is not added; `--school-entry-at-6` (convention, not statute: a child aged 6 at the end of
the year is taken to start the first grade that year, as Eurostat's earn_nt_net 2025 households do; without it the
increase needs `skSchoolEntry`, since the statute ties it to the actual school start, not to an age); the default is the text in force from 15. 3. 2025, which § 52zzzd applies to
the whole 2025 return (ods. 11 also on the "navýšený základ dane"), as Finančná správa computes it (FINDINGS F3).
-/

namespace SkTax26
open TaxKernel Lean

def arrAt (j : Json) (k : String) (i : Nat) : Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.getD i Json.null
  | _ => Json.null

def jInt? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (numToInt n)
  | _ => none

def jBool? (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

def eur (x : Int) : Int := 100 * x

/-- The tax year: 2022-2025 are modelled (`years.json`); other years are computed with the nearest one. -/
-- Y2026 (builder 2): tax year 2026 is its own year in the copy
def yearOf (c : HouseholdLine) : Nat := if c.year = 2026 then 2026 else max 2022 (min 2025 c.year)

/-- Actual history for an ordinary adult proprietor active throughout the year, with no
insurance interruptions or pension/disability exception. All four required fields must be present.
ZSP§139(2),§21(1),(2)2025,§293gma2026; filing extension is a factual deadline status.
History profits are adjusted pre-contribution bases in EUR; current health remains current-year.
Missing history leaves the explicitly disclosed steady-income estimate. -/
def socialHistoryOf (r : Lean.Json) : Option SeSocialHistory := do
  let j ← match r.getObjVal? TaxKernel.K.«skSocialHistory».name with
    | .ok (.obj o) => some (Lean.Json.obj o)
    | _ => none
  let earlier ← jInt? j "earlierProfit"
  let prior ← jInt? j "priorProfit"
  let receipts ← jInt? j "priorReceipts"
  let insured ← jBool? j "insuredJanuary"
  return { earlierProfit := eur earlier
           priorProfit := eur prior
           priorReceipts := eur receipts
           insuredJanuary := insured
           extendedReturn := (jBool? j "extendedReturn").getD false }

def toPerson (c : HouseholdLine) (i : Nat) (a : Adult) : Person :=
  let r := arrAt c.raw "adults" i
  let (rec, prof) := match jInt? r "skReceipts" with
    | some rc =>
      let ex := match jInt? r "skExpenses" with
        | some e => eur e
        | none => min (pctD (pos (eur rc)) pausalPct) pausalCap
      (eur rc, eur rc - ex)
    | none => (pos (eur a.selfEmployment), eur a.selfEmployment)
  -- ZZP §11(3), §13(11)(a): actual employment days in January through December, years2025/2026.
  let employmentDays := match r.getObjVal? TaxKernel.K.«skEmploymentDaysByMonth».name with
    | .ok (.arr ds) => ds.toList.mapM fun d => match d with
        | .num n => some (numToInt n)
        | _ => none
    | _ => none
  { wages := eur a.wages, receipts := rec, profit := prof, pension := eur a.pension,
    -- Statutory old-age pension at year start (explicit skStatutoryPensionAtYearStart or canonical pension > 0; ZSP§19(3)(b),§128(4)2025/§128(3)2026).
    oldAgeAtYearStart := (yearOf c == 2025 || yearOf c == 2026) && statutoryOldAgeAtYearStart r,
    socialHistory := if yearOf c = 2026 then socialHistoryOf r else none,
    employmentDaysByMonth := employmentDays,
    dds := eur ((jInt? r "skDds").getD 0), year := yearOf c,
    healthAllowanceExcludedDays := (jInt? r "skHealthAllowanceExcludedDays").getD 0,
    healthMinimumExcludedDays := (jInt? r "skHealthMinimumExcludedDays").getD 0 }

def toKids (c : HouseholdLine) (schoolAt6 : Bool := false) : List Kid :=
  c.children.zipIdx.map fun (k, i) =>
    let r := arrAt c.raw "children" i
    { age := k.age, birthMonth := (jInt? r "skBirthMonth").getD 0, fromMonth := (jInt? r "skFromMonth").getD 1,
      student := (jBool? r "skStudent").getD false,
      schoolEntry := (jBool? r "skSchoolEntry").getD (schoolAt6 && k.age == 6) }

def run (args : List String) (c : HouseholdLine) : HhOut × List Person :=
  let ps0 := c.adults.zipIdx.map fun (a, i) => toPerson c i a
  let n := ps0.length
  -- investment income: equal shares for a couple (§ 4 ods. 8), else adult 0
  let share (x : Int) (i : Nat) : Int :=
    if n == 2 && c.married then (if i == 0 then half1 x else half2 x) else (if i == 0 then x else 0)
  let gainsExempt := (c.bool? "skGainsExempt").getD false
  let ps := ps0.zipIdx.map fun (p, i) =>
    { p with rental := eur (share c.rentalIncome i),
             gains := if gainsExempt then 0 else eur (share c.capitalGains i),
             dds := if i == 0 then p.dds + eur c.pensionContributions else p.dds }
  let kids := toKids c (args.contains "--school-entry-at-6")
  -- §11(4)(a), footnote63a: 571/2009 §3(2)(a), «do troch rokov veku».
  -- Ordinary full-year care only; a partial-year claim needs the monthly facts in §11(5).
  let qualifyingCare := kids.any fun k => decide (0 ≤ k.age ∧ k.age < 3 ∧ k.fromMonth ≤ 1)
  let o : Opts :=
    { married := c.married, spouseEligible := (c.bool? "skSpouseEligible").getD (c.married && qualifyingCare),
      bonusBy := (c.int? "skBonusBy").map Int.toNat, pooledTaper := !(args.contains "--statute-taper" || args.contains "--eurostat"),
      divRate := if yearOf c ≤ 2024 then divRateFor (yearOf c)
        -- §43(1)(a): "7 % z príjmov podľa odseku 3 písm. r) a s)".
        -- §52zzz(4),§52zzzb(5): actual2024 profits are conditional; an absent period is not assigned2024.
        else ((c.int? "skDivProfitYear").map divRateForProfitPeriod).getD divRateNew,
      year := yearOf c }
  (household ps kids (eur c.interest) (eur c.dividends) o, ps)

def toEur (x : Int) : Int := rh x 100

def personJson (x : Person × PersonOut × TaxOut) : Json :=
  let (_, p, t) := x
  Json.mkObj [("zd5_cents", toJson p.zd5), ("zd6_cents", toJson p.zd6), ("ncz_cents", toJson t.ncz),
    ("nczSpouse_cents", toJson t.nczSp), ("baseA_cents", toJson t.baseA), ("baseB_cents", toJson t.baseB),
    ("taxA_cents", toJson t.taxA), ("taxB_cents", toJson t.taxB), ("eeSocial_cents", toJson p.eeSocial),
    ("eeHealth_cents", toJson p.eeHealth), ("seSocial_cents", toJson p.seSocial), ("seHealth_cents", toJson p.seHealth),
    ("otherHealth_cents", toJson p.otherHealth)]

def outWith (args : List String) (c : HouseholdLine) : Out :=
  let (h, _) := run args c
  Out.make c "SK" "EUR" (toEur h.incomeTax) (employeeSocial := toEur h.contributions) (benefits := toEur h.pridavok)
    (detail := [Out.d "taxableIncome" (toEur h.taxable), Out.d "taxBeforeCredits" (toEur h.taxBeforeBonus),
      Out.d "taxBonus" (toEur h.bonus), Out.d "bonusBy" h.bonusBy, Out.d "withheldFinal" (toEur h.withheld),
      Out.d "incomeTax_cents" h.incomeTax, Out.d "taxBeforeBonus_cents" h.taxBeforeBonus,
      Out.d "taxable_cents" h.taxable, Out.d "bonus_cents" h.bonus, Out.d "contributions_cents" h.contributions,
      Out.d "pridavok_cents" h.pridavok, ("persons", Json.arr (h.persons.map personJson).toArray)])
    (unsupported := ["Employee social2025/2026: canonical pension > 0 or per-adult skStatutoryPensionAtYearStart oldAge/earlyOldAge applies statutory old-age pensioner disability/unemployment exemption (ZSP § 19(3)(b), § 128(4) 2025 / § 128(3) 2026); set skStatutoryPensionAtYearStart to another value for non-old-age or midyear awards. Disability/unemployment premiums then cease; other ordinary components and health remain. Pension amount/age alone is not this category; midyear awards, other pension classes and pensioner business insurance require further facts.", "SZČO social: actual prior returns and January insurance status require per-adult skSocialHistory (earlierProfit, priorProfit, priorReceipts, insuredJanuary, extendedReturn); absent or incomplete history uses a steady-income estimate, which cannot represent differing current income with identical prior returns; supported history is an ordinary adult proprietor active all year, with no interruptions or pension/disability exception",
      "health 2022-2026: ordinary full-year employment uses §§13a/13b; actual eligibility and minimum exemptions require skHealthAllowanceExcludedDays/skHealthMinimumExcludedDays; disability rates and pension-recipient health settlement not modelled; SZČO minimum bases use published2025/2026 amounts; monthly employment duration uses skEmploymentDaysByMonth; state-payer days and business interruptions require further facts; earlier-year SZČO minimum indexing remains incomplete",
      "tax losses and their carry-forward (§ 30) not modelled; a negative business base is set to 0",
      "prídavok: the príplatok k prídavku (§ 8 ods. 2) not modelled; the 110 € school-entry increase (§ 8 ods. 1 písm. b)) only with skSchoolEntry or --school-entry-at-6",
      "§ 33 ods. 9 (90 % domestic income) assumed met; §11(4) spouse qualification: ordinary full-year care of a child under3, or actual qualifying status via skSpouseEligible; §11(5) partial-year claims and under6 special conditions not modelled"] ++
      -- Y2026 (builder 2)
      (if yearOf c = 2026 then ["tax year 2026: § 15 písm. a) bands 19/25/30/35 % (ŽM 284,13) and employee health 5 % applied; § 11 NCZD (taxpayer and spouse: 21 / 91,8 / 51,6 x ŽM, ZD/3; 19,2 / 154,8 / 70,8 x ŽM) and the employee social ceiling 16 764 / month (B) applied; § 33 bonus and its taper (27 432 EUR, 1,5 x 12 x 1 524; FS2026 official indexed amount) applied; SZČO social uses existing2026 minimum/special-base parameters and actual prior returns with skSocialHistory, or an explicitly disclosed steady-income estimate without that history; prídavok and the § 15 písm. a) bod 2 15 % band at 2025 values (not read for 2026: grade C, builder_query); dividend rates by actual profit-period start read for2026 in §43/§52zzz(4)/§52zzzb(5):2017-2023 and2025+7%,2024 10%"] else []) ++
      (if yearOf c ≥ 2025 ∧ c.dividends > 0 then
        if (c.int? "skDivProfitYear").isNone then
          ["dividend profit-period start not supplied: ordinary7% under§43(1)(a) is estimated; actual2024 profits require10%, while historical/mixed/source/recipient classes need actual facts; no profit-period year is assigned"]
        else if (c.int? "skDivProfitYear").getD 0 < 2017 then
          ["pre2017 dividend profit-period income-tax and related health classes not assessed; no ordinary post2017 dividend charge is booked"]
        else []
      else []) ++
      (if yearOf c ≤ 2024 then ["tax year " ++ toString (yearOf c) ++ ": § 11, § 15, § 33/§ 52zzn/§ 52zzp, prídavok, employee contributions and the dividend rate are year-specific (dated texts in refs/slovlex); the social ceiling uses the ŠÚ average wage of t-2 (no dated legal text held); SZČO bases, the § 6 ods. 10 / § 15 písm. a) bod 2 business amounts and the bonus meal-subsidy exclusion use 2025 rules"] else []))

def country : Country :=
  { code := "SK", name := "Slovakia", currency := "EUR", year := "2025", compute := outWith [],
    computeWith := outWith }

end SkTax26
