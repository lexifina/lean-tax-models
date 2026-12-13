import TjGlobal.Model
import TjGlobal.Y2026.Budget
import TjGlobal.Y2026.Req56OverCollectedInterest
import TjGlobal.Y2026.Req72VehicleTransportTax
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tajikistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/tj.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tj_cfg.json`.

| 2025 family | 2026 |
|---|---|
| every 2025 family and the PIT | unknown (C): not researched for 2026 |
| 3000, 4200, 4300 | not levied (a reviewer citations, A; builder 4) |
-/

namespace TjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String := []  -- L057 (reviewer D14 2026-12-12): the generated body filtered the 2025 families by `[].contains f.name` (always false), so it listed nothing

def corporate26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let bp := if g.company.flags.contains "financial" || g.company.flags.contains "mobile" then 2000 else 1800
      let regime : CorpRegime := { TjGlobal.Corporate.cit g.company with sched := Schedule.flat bp }
      TjGlobal.Corporate.incomeCharges g regime "TaxCode183(4),397(13), officialTaxCommittee edition17June2026 read: production13% expires31Dec2025,18% from1Jan2026; financial/mobile20%, other18%; loss mechanics retain2025 model, full2026 coverage unverified"
      ++ TjGlobal.Corporate.withholdingCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "production-check", entity := .company, household := { id := "production-check" }, company := { profit := 1000000, flags := ["production"] } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "finance-check", entity := .company, household := { id := "finance-check" }, company := { profit := 1000000, flags := ["financial"] } } []).map (·.due)) == [200000]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 tax on real estate (Tax Code art. 348)" => .replace [TjGlobal.Property.realFamily Budget.indicator26 "Budget Law 2026 art. 24 (1)"]
  | "1100 annual private share sales" => .same "TC 183(3),189(1)(12)(в),197(2)-(3),213-217,366(8); June 2026 edition: individual annual private share gains and losses"
  | "1100 ordinary personal home sale" => .same "TC 183(3),189(1)(11),213-215; 17 June 2026 official edition: ordinary short-held home gain 15%, two-year private-property test"
  | "1200 corporate income tax and withholding" => .replace [corporate26]
  | "1100 annual foreign portfolio income" => .same "TC 181,183(3),187,219-221; official June 2026 edition: single-rate ordinary foreign portfolio income, no credit claimed"
  | "1100 capital income (final/schedular)" => .same "TaxCode237(1)-(2),238(1)-(3), officialTaxCommittee edition17June2026 read: individual dividends/interest12% final; domestic ordinary recipients as in2025 model"
  | "2200 employer social contributions" => .same "Tax Code arts. 328, 330, 332(1), edition of 17 June 2026: барои муассисаҳои буҷетӣ - 25 фоиз; барои ташкилотҳои дигар - 20 фоиз"
  | "5111 VAT" => .same "Tax Committee edition 17 June 2026, TC 264(1)(2),397(4): ordinary standard supplies 14%, ordinary domestic hotel and catering services 7%; not a verification of all exemptions, reduced-rate supplies or input credits"
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ canon => (Budget.out canon).toJson) Budget.evidence,
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (an archived copy 20250613081850), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, workB/fetch/notlevied/tj_tc_20251217_tj.pdf, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; research reviewer G A, 2026)" },
               { oecd := .wealth, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (an archived copy 20250613081850), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, workB/fetch/notlevied/tj_tc_20251217_tj.pdf, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; research reviewer G A, 2026)" },
               { oecd := .estate, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (an archived copy 20250613081850), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, workB/fetch/notlevied/tj_tc_20251217_tj.pdf, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; research reviewer G A, 2026)" }],
    notes := ["Tajikistan 2026: kernel 2.10.0 dated model; family statuses in TjGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl", "TJ 4400: securities transaction tax not levied in 2026 (Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24, closed list of taxes; research reviewer G, A); the 4400 state duty on notarised transfers of property is levied and not modelled (C)"],
    keepUnsupported := false,
    unsupported := fun args g =>
      TjGlobal.Consumption.vatCoverage g ++
      TjGlobal.Corporate.unsupported args g ++
      (if TjGlobal.Capital.giftReview g Budget.indicator26 then ["1100 personal income tax on gifts not determined: one person's reported gifts of unclassified donor type exceed 100 annual calculation indicators. The exemption for gifts from individuals differs from that for gifts from legal entities (Tax Code art. 189(1)(2),(3)(a)); no tax on those transfers is included here."] else []) ++
      (if TjGlobal.Capital.homeSaleReview g then ["1100: tax on the detailed home sale is not determined. Check the seller, acquisition and sale dates, adjusted basis, use, loss offsets and separate aggregate gains (Tax Code arts. 183, 189, 197, 213-217)."] else []) ++
      (if TjGlobal.Capital.portfolioReview g then ["1100: foreign portfolio tax is not determined for this return. Check the recipient, source, other income, exempt distributions, foreign deductions or losses and evidence of foreign tax paid (Tax Code arts. 181, 183, 187, 219-221). No foreign portfolio assessment or credit is included for these detailed records."] else []) ++
      (if TjGlobal.Capital.shareReview g then ["1100: private share sale tax is not determined for these records. Check the seller, purchase basis, attributable consideration, any special transaction, other taxable property and loss balances (TC arts. 189, 197, 213-217, 366)."] else []) ++
      (if TjGlobal.Capital.shareLoss g then ["1100: a seller has an unabsorbed private property loss. No current relief against another taxpayer or general income; a future offset against eligible gains within three years is not computed (TC art. 197(2)-(3))."] else []) ++
      (if g.assets.any (fun asset => asset.kind == .home || asset.kind == .realEstate || asset.kind == .land) || TjGlobal.Property.hasFlatProfile g
       then (TjGlobal.Property.unsupported args g).filter (fun s => !s.startsWith "5200 motor vehicle tax")
       else []) ++ droppedNotes args g }

/-- State duty on notarising a sale of immovable property (3 Dec 2026). Закон Республики Таджикистан «О
государственной пошлине» (No. 19 of 28 February 2004; consolidated copy of the Ministry of Justice, adliya.tj,
amended to the Law No. 2006 of 13 November 2023; read 3 Dec 2026), ст. 4 ч. 7 п. 1: «за удостоверение договоров
отчуждения (купля-продажа, дарение, мена и др.) недвижимого имущества (жилых домов, квартир, дач ...) для одного
квадратного метра общей площади в размере»: в) to other natural and legal persons: «городе Душанбе - 40 % показателя
для расчетов; городе Худжанд - 30 %; городах Бохтар, Куляб и Хорог - 20 %; других городах и поселках - 10 %», in the
countryside 5 %; lower percentages for children, spouse and parents (а) and for siblings, grandchildren and
grandparents (б). The показатель для расчетов of 2026 is 78 somoni (Budget Law 2026 art. 24 (1)). The duty is paid
by the persons who apply for the notarial act: it is booked on the purchaser's line. Inputs on the purchase:
`areaM2` (total area; without it nothing is booked and the line is listed) and `region` (dushanbe, khujand,
bokhtar, kulob, khorog, town, rural; absent: the capital, Dushanbe). Amendments of 2024 to 2026 could not be
checked; the family rates of а) and б) are not applied. -/
def tjPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

def tjDutyPercent (region : String) : Int :=
  let r := region.toLower
  if r == "" || r == "dushanbe" then 40 else if r == "khujand" then 30
  else if r == "bokhtar" || r == "kulob" || r == "kulyab" || r == "khorog" then 20
  else if r == "rural" then 5 else 10

def stateDutySale26 : Family :=
  { name := "4400 State duty on notarising a sale of immovable property", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !(p.kind == .home || p.kind == .realEstate) then none else
        let area := TaxKernel.K.«areaM2».int (tjPurchaseJson g i)
        if area ≤ 0 then none else
        some (flatCharge .transactions "State duty, notarised sale of immovable property" (divR .down (area * tjDutyPercent p.region * Budget.indicator26) 100)
          (event := s!"purchase {i + 1}") (base := area)
          (statute := "Law on State Duty art. 4 (7) 1) в): per m2 of total area, 40 % (Dushanbe) to 5 % (countryside) of the calculation indicator (78 somoni in 2026)")) }

def stateDutySaleNotes26 (g : CanonGlobal) : List String :=
  if (g.purchases.zipIdx.any fun (p, i) => (p.kind == .home || p.kind == .realEstate) && TaxKernel.K.«areaM2».int (tjPurchaseJson g i) ≤ 0) then
    ["4400 State duty on notarising a sale: a purchase without areaM2 is not computed (the duty is charged per square metre of total area)"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stateDutySale26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 500000 }] } []).map (·.due)) == []
#guard tjDutyPercent "Dushanbe" == 40 && tjDutyPercent "rural" == 5

def model : GlobalModel :=
  { TjGlobal.model.forYear plan with
    families := (TjGlobal.model.forYear plan).families ++ [stateDutySale26, Req56OverCollectedInterest.family, Req72VehicleTransportTax.family],
    unsupported := fun args g => (TjGlobal.model.forYear plan).unsupported args g ++ stateDutySaleNotes26 g ++ Req56OverCollectedInterest.unsupported g ++ Req72VehicleTransportTax.unsupported g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: statute (Law on State Duty art. 4(7)1)(в), global/asiapac/tj/law/state_duty_art4_20231217.md): "шаҳри Душанбе - 40 %", "шаҳри Хуҷанд - 30 %", "шаҳрҳои Бохтар, Кӯлоб ва Хоруғ - 20 %", "дигар шаҳрҳо ва шаҳракҳо - 10 %", "деҳот - 5 %" of the indicator per m2
#guard tjDutyPercent "dushanbe" == 40 && tjDutyPercent "khujand" == 30 && tjDutyPercent "kulob" == 20 && tjDutyPercent "town" == 10 && tjDutyPercent "rural" == 5

end TjGlobal.Y2026

namespace TjGlobal
open TaxKernel TaxKernel.Global

/-- Tajikistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TjGlobal
