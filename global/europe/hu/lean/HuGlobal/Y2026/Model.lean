import HuGlobal.Model
import HuGlobal.Y2026.Consumption
import HuGlobal.Y2026.Other
import HuGlobal.Y2026.PitLine

/-!
# Hungary: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| ÁFA | changed 1.9.2026: 3/B medicines 0 % (jogtar) | Y2026/Consumption.lean |
| alcohol excise | changed (TEDB) | Y2026/Consumption.lean |
| tobacco, fuel excise | C | |
| CIT | unchanged | |
| PIT, others | unknown | |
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
      ((HuGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && ["Excise duty on cigarettes"].contains ch.tax).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Társasági adó" =>
    .same "Tao. 19. §: 9 % (TEDB CIT situation 2026, secondary B; net.jogtar.hu text current at 2026-11 read by the 2025 model)"
  | "5111 Általános forgalmi adó" => .replace (HuGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "5200 Gépjárműadó (11)" => .replace HuGlobal.Y2026.Other.gjtFamilies
  | "5200 Cégautóadó" => .replace HuGlobal.Y2026.Other.cegFamilies
  | "1100 Árfolyamnyereség adója" =>
    .replace ((HuGlobal.model0.families.filter (·.name == "1100 Árfolyamnyereség adója")).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with event := (if ch.event == "disposals 2025" then "disposals 2026" else ch.event), statute := ch.statute ++ "; 2026: Szja tv. 8. § (1) 15 %, 67. § (1) untouched in 2025-26 (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read)" } })
  | "1200 Személyi jövedelemadó (külföldi magánszemély: osztalék, kamat) (9)" =>
    .same "Szja tv. 8. § (1) 15 %, 65. § (1), 66. § (1) untouched in 2025-26 (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read)"
  | "4400 Visszterhes vagyonátruházási illeték (ingatlan)" =>
    .same "Itv. 19. § (1) 4 % to HUF 1 billion, 2 % above, at most HUF 200 million (set by 2023. évi XXXIX. tv.) untouched (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read)"
  | "2200/3000 employer contributions" =>
    .same "Szocho tv. 2. § (1) 13 % (set by 2021: CXXXI. tv.); NAV booklet 49 (2026-01-16) the same (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read)"
  | "4300 Öröklési illeték" =>
    .same "Itv. 12. § (1) 18 %, 16. § (1) i), j) exemptions untouched (njt.jog.gov.hu consolidated text in force on 2026-11-22, footnotes read)"
  | "1200 Forrásadó (társaságok) (8)" =>
    .same "Tao. as in force on 23.11.2026 (NJT; footnotes cite 2025. évi LIV, LXXXIII, LXXXIV, CXXXVI and 2026. évi XLIX. törvény) has no forrásadó (the word does not occur) and still makes a foreign person a taxpayer only through a belföldi telephely, a sportfióktelep or the disposal of shares in an ingat ..."
  | "6000 Helyi iparűzési adó" =>
    .same "Htv. 39-40. §: base rules and the 2 % ceiling unchanged for 2026 (PwC Hungary, corporate other taxes, and BKIK, read 1 Dec 2026, secondary B); Budapest 2 %"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Szja tv. 2026.X.1 version (jogtar): § 8 (1) 15 %, § 29/A (2) 133 340 / 266 660 / 440 000 all year (NAV prints 133 330), § 29/C 33 335; 426/2025. Korm. r. minimálbér 322 800 / garantált 373 200 (A); NAV: under-25 cap 715 765 (A), under-30 mothers uncapped (A), mothers of three all year (B); derived personal 107 600, szocho minimum 363 150 / 419 850, átalány free and capital ceiling (B); 1.x copy HuGlobal/Y2026/Pit, copy check diff=0, 11 guards; TB 18,5 %, szocho 13 %, családi pótlék kept at 2025 (flagged); mothers of two under 40 not modelled",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are no net wealth/worth taxes in Hungary\" (PwC 1.7.2026)." }],
    notes := ["Hungary 2026: kernel 2.10.0 dated model; family statuses in HuGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => HuGlobal.Other.lbtNotes g ++ HuGlobal.Y2026.Consumption.unsupported args g ++ HuGlobal.Corporate.unsupported args g ++ HuGlobal.Y2026.Other.notes26 g ++ HuGlobal.Capital.unsupported args g ++ HuGlobal.Wealth.unsupported args g ++ HuGlobal.Social.unsupported args g ++ HuGlobal.Cover.kataSupplementalUnsupported g ++ HuGlobal.Cover.kataFullTimeUnsupported g ++ HuGlobal.Cover.kataCompanyUnsupported g ++ (if (g.household.adults.zip (List.range g.household.adults.length)).any
        (fun (a, i) => HuTax26.flatRateOverLimit g.household (HuTax26.rawAdult g.household i) a.selfEmployment) then
      ["flat-rate eligibility ends at the statutory receipts limit; stated gross receipts require booked withdrawal for ordinary PIT, while income that itself exceeds the limit is treated as ordinary personal income; other business profit, dividend and part-year minimum contributions without month-level dates remain unmodelled"] else []) }

def modelBase26 : GlobalModel := HuGlobal.Cover.wrapModel 2026 (HuGlobal.model0.forYear plan)

/-- Építményadó, the municipal building tax (2 Dec 2026). A helyi adókról szóló 1990. évi C. törvény (Htv.) lets
each municipality levy the tax and fix its amount; in Budapest the districts decide (budapest.hu, «Fővárosi
adóügyek», read 2 Dec 2026). The Act's ceilings (Htv. 11-16. §) were not readable on njt.hu on 2 Dec 2026. As an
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

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [epitmenyado26],
    unsupported := fun args g => modelBase26.unsupported args g ++ epitmenyado.unknown g }

#guard (HuGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end HuGlobal.Y2026

namespace HuGlobal
open TaxKernel TaxKernel.Global

/-- Hungary with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end HuGlobal
