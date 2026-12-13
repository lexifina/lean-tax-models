import KgGlobal.Model
import KgGlobal.Y2026.Families
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kyrgyzstan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/kg.json` (agents C2, D2: Tax Code consolidated text of 2026-11-03). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/kg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B) |
| 1200 CIT | unchanged (A; WHT filtered out) |
| 5111 VAT | unchanged (A; sales tax, excise filtered out) |
| 1100, 2200 | unknown |
| 3000, 4200, 4300, STT | not levied (A) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace KgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KgGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding", "5111 НДС, 5112 налог с продаж, 5121 акцизы"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Налог на доход иностранной", "Налог с продаж", "Акциз"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "НК КР ст. 240 (1) 10 % (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03, kyrgyzstan-law) (A); ст. 249(2) items 1, 3, 4 (10 % on non-residents' dividends, interest, royalties, services) identical in ed. 44293 and after Law No. 262 (reviewer M3, A)"
  | "5111 НДС, 5112 налог с продаж, 5121 акцизы" => .rework (KgGlobal.Y2026.Families.consumption26Of)
  | "1100 capital income (final/schedular)" => .replace [KgGlobal.Y2026.Families.capital26]
  | "2200 employer social contributions" =>
    .same "Law on tariffs of insurance contributions art. 2 general employer tariff (17.25 %) not touched by Law No. 262 art. 7 (from 1.1.2026; it rewrites arts. 2-1, 6, 9 and repeals 7(1)); the Tariffs law text itself is not in kyrgyzstan-law, Law No. 145 of 6.8.2026 not read (reviewer M3, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    extra := [KgGlobal.Y2026.Families.gift26],
    pit := .same "НК КР ст. 197 in the Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law): headline 10 % unchanged (reviewer C2); the 1 % rate for persons working through a tax agent's information system (ст. 197 (3) 1) is not in the 1.x (as for 2025, FIXES_2025); employee tariffs read in the official tax-authority Tariffs Law, art. 2-2(2), version 2026-07-22: 10 % ordinary, 8 % state pensioner, 2 % pensioner at a homeowners association from 2026 (Law 243 arts. 11(1), 17); special disability and other categories not modelled",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: not levied in 2026: Tax Code of 18 Jan 2022 art. 37 (kyrgyzstan-law, consolidated text of 2026-11-03, statya-037.md; last amended by Law No. 136 of 23.07.2024) lists every tax: income tax, profit tax, VAT, excise, subsoil taxes, sales tax ( (reviewer D2, A)" },
               { oecd := .wealth, why := "Not levied in 2026: Tax Code art. 37 (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law)) lists every tax; no net wealth tax (reviewer D2, A)" },
               { oecd := .estate, why := "Not levied in 2026: Tax Code art. 37 (Tax Code of 18 Jan 2022, consolidated text of 2026-11-03 (kyrgyzstan-law)) lists every tax; no inheritance or gift tax (reviewer D2, A)" }],
    notes := ["Kyrgyzstan 2026: kernel 2.10.0 dated model; family statuses in KgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KgGlobal.Social.unsupported args g }

/-- Налог на имущество on a dwelling (3 Dec 2026). Налоговый кодекс Кыргызской Республики, раздел XIII, edition of
6 August 2026 of the Ministry of Justice database (cbd.minjust.gov.kg, held copy, read 3 Dec 2026), as rewritten by
the Law No. 243 of 29 October 2025. Ст. 373: the owner pays; ст. 376 (1): «Налоговой базой налога на имущество для
здания, помещения, сооружения и земельного участка является площадь ... в квадратных метрах»; ст. 380 (1) 1):
«Н = (НБж ⨯ Сж ⨯ Ки) + (НБзу ⨯ Сзу ⨯ Ки)»; ст. 379 (1) 1), soms per square metre by place and wall material:
«г.Бишкек 63 / 42 / 1,8» (brick, wood, concrete, blocks, glass, sandwich panel / adobe, slag block, metal and other
materials / the plot of the house), «г.Ош 57 / 38 / 1,8», other places down to 5,5 / 3,5 / 0,12; ст. 409 (1) 1):
not taxed is «площадь только одного объекта жилого здания или помещения» up to, in a city of 500 thousand or more,
150 m2 for a house and 80 m2 for a flat (larger areas in smaller places).
Inputs on the asset: `areaM2` (floor area; without it nothing is booked and the line is listed); `kgRatePerM2`
(the table figure for the place and material; default the capital, Bishkek, 63); `kgHouse` (true: a house, 150 m2
not taxed; else a flat, 80 m2), for the first `home` only; `kgLandAreaM2` and `kgLandRatePerM2` (default 1,8) for
the plot. The inflation coefficient Ки of 2026 fixed by the tax authority was not readable and is taken as 1.
Not applied: the larger tax-free areas of smaller places, the exclusion of foreign citizens (ст. 409 (1-1)), the
50 % reduction of ст. 409 (2), the land exemptions of ст. 411. -/
def kgAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def kgRate (j : Lean.Json) (k : String) (dNum dDen : Int) : Int × Int :=
  match j.getObjValD k with
  | .num n => if n.mantissa > 0 then (n.mantissa, (10 : Int) ^ n.exponent) else (dNum, dDen)
  | _ => (dNum, dDen)

def kgPropertyTax (area exempt rn rd land ln ld : Int) : Int :=
  divR .down (max 0 (area - exempt) * rn) rd + divR .down (max 0 land * ln) ld

def nalogNaImushchestvo26 : Family :=
  { name := "4100 Налог на имущество (жилой объект)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let firstHome := (g.assets.zipIdx.find? fun (a, _) => a.kind == .home).map (·.2)
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) then none else
        let j := kgAssetJson g i
        let area := TaxKernel.K.«areaM2».int j
        if area ≤ 0 then none else
        let exempt : Int := if firstHome == some i then (if TaxKernel.K.«kgHouse».bool j then 150 else 80) else 0
        let (rn, rd) := kgRate j "kgRatePerM2" 63 1
        let (ln, ld) := kgRate j "kgLandRatePerM2" 18 10
        let due := kgPropertyTax area exempt rn rd (TaxKernel.K.«kgLandAreaM2».int j) ln ld
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Налог на имущество, жилой объект" due (event := s!"asset {i + 1}") (level := .local) (base := area)
          (statute := "Налоговый кодекс ст. 376, 379 (1) 1), 380 (1) 1), 409 (1) 1): soms per m2 by place and wall material (Bishkek 63), one dwelling free to 80 m2 (flat) or 150 m2 (house)")) }

def nalogNaImushchestvoNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  if (g.assets.zipIdx.any fun (a, i) => (a.kind == .home || a.kind == .realEstate) && TaxKernel.K.«areaM2».int (kgAssetJson g i) ≤ 0) then
    ["4100 Налог на имущество: a dwelling without areaM2 is not computed (the tax is charged per square metre)"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kgPropertyTax 100 80 63 1 0 18 10 == 1260
#guard kgPropertyTax 200 150 63 1 400 18 10 == 3870

/-- Individual entrepreneur social insurance contributions (2300): Law No. 8 of 24 Jan 2004 arts. 6(1) (>=6%) and
6(2-1) (>=3% market traders), active 2026-07-22, on prior-year average monthly wage (2026 STI republic average: 36,047 KGS). -/
def famSe26 : Family :=
  { name := "2300 Страховые взносы ИП", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        let adult := (TaxKernel.K.«adults».arr g.household.raw)[k]?.getD Lean.Json.null
        if a.selfEmployment > 0 && TaxKernel.K.«kgEntrepreneurSocial».bool adult then
          let avgMoRaw := TaxKernel.K.«avgMonthlyWage».int g.household.raw
          let avgMo := if avgMoRaw > 0 then avgMoRaw else 36047
          let rateBp := if TaxKernel.K.«kgMarketTrader».bool adult then 300 else 600
          let annualBase := 12 * avgMo
          let due := divR .down (rateBp * annualBase) 10000
          some (flatCharge .sscSelf "Страховые взносы ИП" due (event := s!"adult {k + 1}") (level := .social) (base := annualBase)
            (statute := "Law No. 8 of 24 Jan 2004 arts. 6(1), 6(2-1): >=6% (>=3% market traders) of prior-year average monthly wage (2026 STI table: 36,047 KGS/mo)"))
        else none }

def model : GlobalModel :=
  { KgGlobal.model.forYear plan with
    families := (KgGlobal.model.forYear plan).families ++ [nalogNaImushchestvo26, famSe26],
    unsupported := fun args g => (KgGlobal.model.forYear plan).unsupported args g ++ nalogNaImushchestvoNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard KgGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 НДС, 5112 налог с продаж, 5121 акцизы"].all fun n => (KgGlobal.model.families.filter (·.name == n)).length == 1
private def sg (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: statute (Tax Code arts. 379(1)1), 380(1)1), 409(1)1): Bishkek 63 som/m2, first dwelling free to 80 m2 (flat) or 150 m2 (house); land 1.8 som/m2)
-- flat 123 m2 + land 457 m2: (123-80)*63 = 2709 + floor(457*1.8 = 822.6) = 822 -> 3531; house 223 m2: (223-150)*63 = 4599 + 822 = 5421;
-- kgRatePerM2 6.3 on the flat: floor(43*6.3 = 270.9) = 270 + 822 = 1092
#guard (nalogNaImushchestvo26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"home\", \"value\": 1, \"areaM2\": 123, \"kgLandAreaM2\": 457}]}") []).map (·.due) == [3531]
#guard (nalogNaImushchestvo26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"home\", \"value\": 1, \"areaM2\": 223, \"kgHouse\": true, \"kgLandAreaM2\": 457}]}") []).map (·.due) == [5421]
#guard (nalogNaImushchestvo26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"home\", \"value\": 1, \"areaM2\": 123, \"kgRatePerM2\": 6.3, \"kgLandAreaM2\": 457}]}") []).map (·.due) == [1092]
-- provenance: statute (Tariffs Law No. 8 of 2004 art. 6(1) 6 %, art. 6(2-1) 3 % market traders, of the average monthly wage; 2026 STI table 36 047 som)
-- 12*36047 = 432564: 6 % floor(25953.84) = 25953; 3 % floor(12976.92) = 12976
#guard (famSe26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0, \"selfEmployment\": 500000, \"kgEntrepreneurSocial\": true}]}}") []).map (·.due) == [25953]
#guard (famSe26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0, \"selfEmployment\": 500000, \"kgEntrepreneurSocial\": true, \"kgMarketTrader\": true}]}}") []).map (·.due) == [12976]

end KgGlobal.Y2026

namespace KgGlobal
open TaxKernel TaxKernel.Global

/-- Kyrgyzstan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KgGlobal
