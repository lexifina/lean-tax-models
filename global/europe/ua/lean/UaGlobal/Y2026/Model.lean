import UaGlobal.Model
import TaxKernel.Global2
import TaxKernel.Global2.ExciseRule
import TaxKernel.Global2.MultiYear
import UaGlobal.Y2026.PitLine
import UaGlobal.Y2026.Other

/-!
# Ukraine: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ua.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ua_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (ПМ 3 328, A) | Y2026/PitLine.lean, Y2026/Pit/ |
| ЄСВ employer | monthly ceiling updated for 2026 | Social.lean; owner ssc_metadata_config.json |
| others | unknown | |
-/

namespace UaGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Read Rada TaxCode215.3.1 edition17September2026, held12October2026.
Ordinary CN2208 spirits133.31 perlitre pure; qualified wholly fermented stillwine
over1.2% through15% at0.01 perlitre. Othercategories/retaillevies andlateramendments qualified. -/
def alcoholFamily26 : Family :=
  { name := "5121 Акцизний податок (пиво, електроенергія)", covers := [.excise],
    run := fun a g p =>
      (UaGlobal.Consumption.excF [UaGlobal.Consumption.beer25, UaGlobal.Consumption.elec25]).run a g p
      ++ ((exciseRuleCharges
           UaGlobal.Consumption.alcoholHeadline2025 g).map fun ch =>
           { ch with statute := ch.statute ++ "; Rada TaxCode215.3.1 edition17September2026, heldofficialsource12October2026, read26November2026: ordinaryCN2208 spirits133.31UAH/Lpure; whollyfermentedstillwine greater1.2% through15%0.01UAH/L. Declaredcategory/fermentation assumed; otheralcoholcategories, separate retaillevies, lateramendments, release/exemption and currencyrounding facts unverified." }) }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 Private cash gifts" =>
    .same "Tax Code174.1(ґ),174.2.1-2,174.6,167.2 and XX/10/16-1(1.2,1.3,1.7): resident private cash gifts 5% PIT plus5% levy; zero-rate exceptions retained; official editions15June2025 and17September2026 read27November2026"
  | "2200/3000 employer contributions" =>
    .same "Budget4695-IX art8/32 (edition24June2026): ordinary monthly base capped at 20 x 8647 = 172940; Law2464-VI art7(3),8(5), DPS2026 general22%; Social family selects the year, twelve equal months; special service compensation excluded"
  | "5121 Акцизний податок (пиво, електроенергія)" => .replace [alcoholFamily26]
  | "5111 Податок на додану вартість" =>
    .same "ПКУ редакція від 17.09.2026 (zakon.rada.gov.ua via IA 2026-10-12, europe/ua/law) vs 15.06.2025: п. 193.1 (20 / 7 / 14 / 0 %) identical (errata reviewer L3 ua 1, A)"
  | "1200 Податок на прибуток підприємств" =>
    .same "ПКУ редакція від 17.09.2026 (zakon.rada.gov.ua via IA 2026-10-12, europe/ua/law) vs 15.06.2025: п. 136.1 (18 %) and п.п. 141.4.2 (15 % on non-residents) identical (errata reviewer L3 ua 3, 4, A)"
  | "1200 Податок на доходи нерезидентів (послуги) (pass 8)" =>
    .same "ПКУ редакція від 17.09.2026 (zakon.rada.gov.ua via IA 2026-10-12, europe/ua/law) vs 15.06.2025: п.п. 141.4.1-141.4.2 identical (errata reviewer L3 ua 5, A)"
  | "5200 Транспортний податок (pass 11)" => .replace UaGlobal.Y2026.Other.families
  | "4100 Property area assessment" =>
    .same "ПКУ266.4.1,266.4.3,266.5.1,266.7.1-1,266.8.1 unchanged in held17September2026edition; Budget4695-IX art8 supplies8647 minimum wage for rate ceiling; local rate remains an input"
  | "4400 Державне мито (real estate sales)" =>
    .same "Декрет КМУ 7-93 про державне мито: zakon.rada.gov.ua card (IA 2026-10-04): current edition 19.11.2022 (2010-IX), the 3585-IX edition pending; 1 % not re-read (errata reviewer L5 ua 9, B)"
  | "1100 Податок на доходи фізичних осіб і військовий збір від продажу нерухомості (reviewer G3)" => .same "reviewer RW1 2026-11-23: PwC Ukraine 30.6.2026: real estate sold by a resident: the first sale in a calendar year is exempt if held over three years, otherwise 5 % PIT; movable property 5 % (one car sale a year exempt, third and later sales 18 %); non-residents 18 %; plus 5 % military levy (Law 4015-IX, from 1.12.2024, so the same in 2025 and 2026). Deloitte Ukraine 2025 and 2026: capital gains of individuals depend on the source of the gains; transfer of real estate carries no transfer tax but state duty and pension-fund contributions (1 % of the price of real estate purchases). (reviewer G3)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Закон про Держбюджет 2026 № 4695-IX / DPS key indicators 2026 (official): ПМ 3 328, ПСП 1 664, limit 4 660; ПДФО 18 %, військовий збір 5 % unchanged (A); 1.x copy UaGlobal/Y2026/Pit (build/b2/ua_patch26.py)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Податковий кодекс України ст. 9 (п. 9.1 national taxes: profit, PIT, VAT, excise, ecological, rent, customs duty; п. 9.4) and ст. 10 (п. 10.1 local taxes: property tax, single tax; п. 10.2 fees: parking, tourist; п. 10.4); п. 7.3: \"Установлення загальнодержавних податків та зборів, не передбачених цим Кодексом, забороняється. ... Установлення місцевих податків та зборів, не передбачених цим Кодексом, забороняється.\" (zakon.rada.gov.ua/laws/show/2755-17 via Internet Archive: redaction 15.06.2025 (capture 20250624110415) and redaction 17.09.2026 (capture 20261013204133); arts 7.3, 9, 10 identical (workB/fetch/notlevied/ua_pku_wb*.html); research reviewer G A, 2026)" },
               { oecd := .estate, why := "Податковий кодекс України ст. 9 (п. 9.1 national taxes: profit, PIT, VAT, excise, ecological, rent, customs duty; п. 9.4) and ст. 10 (п. 10.1 local taxes: property tax, single tax; п. 10.2 fees: parking, tourist; п. 10.4); п. 7.3: \"Установлення загальнодержавних податків та зборів, не передбачених цим Кодексом, забороняється. ... Установлення місцевих податків та зборів, не передбачених цим Кодексом, забороняється.\" (zakon.rada.gov.ua/laws/show/2755-17 via Internet Archive: redaction 15.06.2025 (capture 20250624110415) and redaction 17.09.2026 (capture 20261013204133); arts 7.3, 9, 10 identical (workB/fetch/notlevied/ua_pku_wb*.html); research reviewer G A, 2026)" }],
    notes := ["Ukraine 2026: kernel 2.10.0 dated model; family statuses in UaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => UaGlobal.Property.propertyNotes g ++ UaGlobal.Consumption.uaVatNotes26 g ++ UaGlobal.G3Gains0.notes26 g ++ UaGlobal.Consumption.excNotes g ++ UaGlobal.Y2026.Other.notes26 g ++ UaGlobal.Social.unsupported args g ++ UaGlobal.Wealth.unsupported args g }

/-- Збір на обов'язкове державне пенсійне страхування on a purchase of real estate (3 Dec 2026). Закон України
«Про збір на обов'язкове державне пенсійне страхування» № 400/97-ВР (zakon.rada.gov.ua, current text read
3 Dec 2026), ст. 1 п. 9: payers are «підприємства, установи та організації незалежно від форм власності та фізичні
особи, які придбавають нерухоме майно, за винятком ... громадян, які придбавають житло і перебувають у черзі на
одержання житла або придбавають житло вперше»; ст. 2 п. 8: the base is «вартість нерухомого майна, зазначена в
договорі купівлі-продажу такого майна»; ст. 4 п. 10: «1 відсоток від об'єкта оподаткування». Real estate here is a
dwelling house or part of one, a flat, a garden house, a dacha, a garage or another permanent building (land is
not in the list). Booked on the purchaser at 1 % of the price; a purchase marked `firstHome` (housing bought for
the first time) is exempt. Not booked: the state duty of 1 % for notarising the contract (Декрет № 7-93 ст. 3 п. 3
а), charged by state notarial offices only; the Decree names no party). -/
def pensionLevyRealEstate26 : Family :=
  { name := "4400 Збір на обов'язкове державне пенсійне страхування (придбання нерухомого майна)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !(p.kind == .home || p.kind == .realEstate) || (p.kind == .home && p.firstHome) then none else
        let due := divR .down p.price 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Збір на обов'язкове державне пенсійне страхування, придбання нерухомого майна" due (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Закон № 400/97-ВР ст. 1 п. 9, ст. 2 п. 8, ст. 4 п. 10: 1 % of the contract value on the purchaser; housing bought for the first time exempt")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pensionLevyRealEstate26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 2000000 }] } []).map (·.due)) == [20000]
#guard ((pensionLevyRealEstate26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 2000000, firstHome := true }] } []).map (·.due)) == []

def model : GlobalModel :=
  { UaGlobal.model.forYear plan with
    families := (UaGlobal.model.forYear plan).families ++ [pensionLevyRealEstate26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UaGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end UaGlobal.Y2026

namespace UaGlobal
open TaxKernel TaxKernel.Global

/-- Ukraine with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end UaGlobal
