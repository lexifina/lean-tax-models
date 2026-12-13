import RuGlobal.Model
import RuGlobal.Y2026.Consumption
import RuGlobal.Y2026.Other
import RuGlobal.Y2026.Req91IpDutyRefund
import TaxKernel.Keys
import RuGlobal.FamilyIds

/-!
# Russia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ru.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ru_cfg.json`.

| 2025 family | 2026 |
|---|---|
| НДС | changed: 22 % from 1.1.2026 (A, 425-ФЗ) | Y2026/Consumption.lean |
| PIT, CIT, others | unknown | |
-/

namespace RuGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Builder 5 (research reviewer I c2025/ru.json entry 11): 2026 единая предельная величина базы 2 979 000 руб.
(Постановление Правительства РФ от 31.10.2025 № 1705, as named by nalog.gov.ru); ст. 425 п. 3 rates 30 % / 15,1 % as
on the FNS page (B; the 2026 consolidated text not read). The SME tariff for 2026 (changed by 425-ФЗ) is not modelled. -/
def contribF26 : Family :=
  { RuGlobal.Social.contribF with
    run := fun _ g _ => RuGlobal.Social.employerCharges (RuGlobal.Social.tariff 2979000)
      "НК РФ ст. 425 п. 3 пп. 1-2 (30 % / 15,1 %, FNS); base 2 979 000 руб. (Постановление № 1705 от 31.10.2025); 2026" g }

-- 3 000 000 of pay: 2026 30 % x 2 979 000 + 15,1 % x 21 000; 2025 827 700 + 36 391
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (RuGlobal.Social.tariff 2979000).amount 3000000 == 896871
#guard (RuGlobal.Social.tariff 2759000).amount 3000000 == 864091
#guard (RuGlobal.Social.tariff 2979000).amount 2000000 == (RuGlobal.Social.tariff 2759000).amount 2000000

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Налог на добавленную стоимость" => .replace RuGlobal.Y2026.Consumption.families
  | "2200 Страховые взносы (единый тариф)" => .replace [contribF26]
  | "5200 Транспортный налог (Москва)" => .replace [RuGlobal.Y2026.Other.tnF26]
  | "1200 Налог на прибыль организаций" => .same "НК РФ ст. 284 п. 1-3, ст. 224 п. 3, ст. 309-310: all 45 federal laws of 2025-26 titled as amending the НК listed (publication.pravo.gov.ru API), the 10 amending part two read: the modelled rates untouched (147-ФЗ and 425-ФЗ change special rates and add foreign-agent exclusions, not modelled; errata H3 ru 3-5)"
  | "1200 Налог у источника (иностранные организации) (pass 8)" => .same "НК РФ ст. 284 п. 1-3, ст. 224 п. 3, ст. 309-310: all 45 federal laws of 2025-26 titled as amending the НК listed (publication.pravo.gov.ru API), the 10 amending part two read: the modelled rates untouched (147-ФЗ and 425-ФЗ change special rates and add foreign-agent exclusions, not modelled; errata H3 ru 3-5)"
  | "5121 Акцизы (алкоголь, сигареты)" => .replace [RuGlobal.Y2026.Consumption.exciseF26]
  | "4400 Государственная пошлина за регистрацию перехода права собственности (reviewer F2)" => .same "Reviewer R20: Russia levies no real-estate transfer tax; the state duty for registering a transfer of ownership (НК ст. 333.33 п. 1 пп. 22) is the 4400 charge. Its rates were restated by 275-ФЗ of 31.07.2025 and applied from 1.1.2025 (ст. 2 п. 4), so 2025 and 2026 have one schedule: individuals 4 000 RUB when the cadastral value of the object (or of the share) is not more than 20 m RUB or not determined; above 20 m RUB, 0,02 % of the cadastral value, at least 0,02 % of the deal price and at most 500 000 RUB, rounded down to whole 100 RUB. No later law amends пп. 22: of the 45 laws of 1.1.2025-22.11.2026 naming the НК, those naming ст. 333.33 (179-ФЗ: пп. 59-61, 66; 142-ФЗ: пп. 105; 187-ФЗ: пп. 146) and the general part-two laws (425-ФЗ item 81, 271-ФЗ, 190-ФЗ) touch other sub-items; the current legalacts.ru text matches 275-ФЗ. Inputs: transfers[].price, property.cadastralValue (buyer pays; organisations 44 000 RUB / 0,2 % above 22 m RUB, max 1 m RUB). (reviewer F2)"
  | "1100 НДФЛ на доходы от продажи имущества и ценных бумаг (reviewer G3)" => .same "reviewer RW1 2026-11-23: Rates (НК ст. 224 п. 1.1): 13 % up to 2,400,000 RUB of the annual base of the resident, 15 % above; same in 2025 and 2026 (R20 read all 45 laws naming the НК). Exemption conditions changed from 1.1.2026 by 425-ФЗ (holding of 3 / 5 years must be continuous; 5-year share exemption restated, ст. 217 п. 17.2) and 15-ФЗ. Builder: brackets_on_base on the net gain (disposals), exemption by holding years, with the 2026 continuity condition not modelled (no input). (reviewer G3)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "НДФЛ 2026 unchanged (B): Федеральный закон от 28.11.2025 425-ФЗ changes no НДФЛ rate (ст. 224) or deduction (ст. 218) per the ФНС notice (research reviewer E, RESEARCH_ERRATA ru); the 2026 text of ст. 224 / 218 not read",
    families := familyYear,
    extra := [RuGlobal.Y2026.Req91IpDutyRefund.family],
    absent := [{ oecd := .wealth, why := "Налоговый кодекс РФ ст. 12 п. 6 with the closed lists of ст. 13 (federal), 14 (regional), 15 (local); only 2025-26 change: налог на игорный бизнес moved from ст. 14 to ст. 13 (425-ФЗ of 28.11.2025): \"Не могут устанавливаться федеральные, региональные или местные налоги и сборы, не предусмотренные настоящим Кодексом.\" (pravo.gov.ru IPS (official), НК РФ ч. 1 text rdk=247 via Internet Archive 2026-06-20 (workB/fetch/notlevied/ru_ips_doc_wb20260620.txt), with per-item amendment notes; cross-check legalacts.ru captures 2025-12-17 (art....; research reviewer G A, 2026)" },
               { oecd := .estate, why := "Налоговый кодекс РФ ст. 12 п. 6 with the closed lists of ст. 13 (federal), 14 (regional), 15 (local); only 2025-26 change: налог на игорный бизнес moved from ст. 14 to ст. 13 (425-ФЗ of 28.11.2025): \"Не могут устанавливаться федеральные, региональные или местные налоги и сборы, не предусмотренные настоящим Кодексом.\" (pravo.gov.ru IPS (official), НК РФ ч. 1 text rdk=247 via Internet Archive 2026-06-20 (workB/fetch/notlevied/ru_ips_doc_wb20260620.txt), with per-item amendment notes; cross-check legalacts.ru captures 2025-12-17 (art....; research reviewer G A, 2026)" }],
    notes := ["Russia 2026: kernel 2.10.0 dated model; family statuses in RuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => RuGlobal.G3Gains0.notes26 g ++ RuGlobal.F2Property9.notes26 g ++ RuGlobal.Y2026.Consumption.unsupported args g ++ RuGlobal.Social.unsupported args g ++ RuGlobal.Y2026.Other.unsupported g ++ RuGlobal.Y2026.Req91IpDutyRefund.notes g }

def modelPreHome : GlobalModel := RuGlobal.Cover.wrapModel 2026 (RuGlobal.model0.forYear plan)

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4400 Государственная пошлина за регистрацию перехода права собственности (reviewer F2)"]

def model : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard RuGlobal.model0.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard RuGlobal.model0.families.all fun f => (f.name == "2200 Страховые взносы (единый тариф)") == (f.id == some RuGlobal.FamilyIds.fam2200)
#guard model.families.all fun f => (f.name == "2200 Страховые взносы (единый тариф)") == (f.id == some RuGlobal.FamilyIds.fam2200)
#guard RuGlobal.model0.families.all fun f => (f.name == "5111 Налог на добавленную стоимость") == (f.id == some RuGlobal.FamilyIds.fam5111)
#guard model.families.all fun f => (f.name == "5111 Налог на добавленную стоимость") == (f.id == some RuGlobal.FamilyIds.fam5111)
#guard RuGlobal.model0.families.all fun f => (f.name == "5200 Транспортный налог (Москва)") == (f.id == some RuGlobal.FamilyIds.fam5200)
#guard model.families.all fun f => (f.name == "5200 Транспортный налог (Москва)") == (f.id == some RuGlobal.FamilyIds.fam5200)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard RuGlobal.model0.families.all fun f => (f.name == "1100 НДФЛ на доходы от продажи имущества и ценных бумаг (reviewer G3)") == (f.id == some RuGlobal.FamilyIds.fam1100AgentG3)
#guard model.families.all fun f => (f.name == "1100 НДФЛ на доходы от продажи имущества и ценных бумаг (reviewer G3)") == (f.id == some RuGlobal.FamilyIds.fam1100AgentG3)
#guard RuGlobal.model0.families.all fun f => (f.name == "4400 Государственная пошлина за регистрацию перехода права собственности (reviewer F2)") == (f.id == some RuGlobal.FamilyIds.fam4400AgentF2)
#guard model.families.all fun f => (f.name == "4400 Государственная пошлина за регистрацию перехода права собственности (reviewer F2)") == (f.id == some RuGlobal.FamilyIds.fam4400AgentF2)
end RuGlobal.Y2026

namespace RuGlobal
open TaxKernel TaxKernel.Global

/-- Russia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end RuGlobal
