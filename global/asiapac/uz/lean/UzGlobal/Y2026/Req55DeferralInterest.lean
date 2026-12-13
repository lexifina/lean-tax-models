import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tax deferral and installment interest (Tax Code art. 100 parts 5-6; tax year 2026)



## Official statutory sources (read 2026-12-04)
1. **Tax Code of the Republic of Uzbekistan** (Law No. ЎРҚ-599 / ЗРУ-599 of 30.12.2019, Chapter 11, arts. 98-101):
   - Official Uzbek text: `https://lex.uz/docs/4674902` (fetched 2026-12-04, sha256
     `a7dfa699ea9b858bcb92da01d7e0dfa2073ba8b597f9cdb2d0273f4b8f91493b`).
   - Held official Russian text: `https://lex.uz/ru/docs/4674893`
     (`global/y2026/workB/fetch/uz/tc.html.txt`, consolidated to 12.12.2026, sha256
     `5fae3b0258cf2ae6722710d167d444950feed412da740cb0b16f38d78a528f9d`).
   - Note on numbering: art. 100 has 6 parts (the request refers to "art. 100 part 7"; the operative
     interest-rate rule is art. 100 part 6 and the 0 % rule is art. 100 part 5).
   - Verbatim operative text (Uzbek, art. 100 part 6, as amended by ЎРҚ-741 of 29.12.2021):
     «Агар солиқни тўлаш бўйича кечиктириш ёки бўлиб-бўлиб тўлаш имконияти ушбу модда иккинчи
     қисмининг 3, 3¹, 4, 5 ва 6-бандларида ва (ёки) тўртинчи қисмида кўрсатилган асосларга кўра
     берилган бўлса, кечиктириш ёки бўлиб-бўлиб тўлаш даврида амалда бўлган Ўзбекистон Республикаси
     Марказий банкининг қайта молиялаштириш ставкасига тенг ставкадан келиб чиққан ҳолда... Ушбу
     модданинг иккинчи қисми 3²-бандида кўрсатилган асосларга кўра фоизлар солиқларни тўлаш
     кечиктириш бўйича қарз суммасига нисбатан кечиктириш даврида амалда бўлган Ўзбекистон
     Республикаси Марказий банки қайта молиялаштириш ставкасининг 50 фоизига тенг ставкадан келиб
     чиққан ҳолда ҳисобланади.»
   - Verbatim operative text (Uzbek, art. 100 part 5, as amended by ЎРҚ-812 of 30.12.2022):
     «Агар солиқларни тўлашни кечиктириш ёки бўлиб-бўлиб тўлаш имконияти ушбу модда иккинчи
     қисмининг 1 ёки 2-бандларида кўрсатилган асослар бўйича берилган бўлса, қарз суммасига
     фоизлар ҳисобланмайди. Агар солиқларни бўлиб-бўлиб тўлаш ушбу модда иккинчи қисмининг
     3³-бандида кўрсатилган асослар бўйича тақдим этилган ва солиқ қарзи бўйича бўлиб-бўлиб тўлаш
     календар йил давомида бир марта фойдаланилган бўлса, фоизлар олти ой давомида ҳам
     ҳисобланмайди.»
   - Textual note: the official Russian text on lex.uz misprints «пункте 32 части второй настоящей
     статьи» instead of «пункте 3²». The model follows the authoritative Uzbek text (`3²`).
   - Art. 100 part 4 (amended by ЎРҚ-1108 of 25.12.2025, effective 01.01.2026): legal entities and
     individual entrepreneurs may pay tax-audit taxes and financial sanctions, cameral-audit taxes,
     and field-audit financial sanctions in 6 equal monthly installments upon notification; interest
     accrues at 100 % of the CBU refinancing rate per art. 100 part 6.

2. **Central Bank of the Republic of Uzbekistan policy / refinancing rate (2026)**:
   - Official page: `https://cbu.uz/ru/monetary-policy/refinancing-rate/` (fetched 2026-12-04,
     updated 9 Nov 2026 16:56, raw HTML sha256
     `c24326eb19db63c9d6346d2d5d53257ec0f9ac865a0364e956c1faaac44ffc8b`).
   - Verbatim equivalence: «Ставка рефинансирования остаётся действительной и равна основной ставке.»
   - Published rate history: 13.5 % from 26.07.2024; raised to 14.0 % on 24.03.2025; maintained at
     14.0 % throughout 2026 (decisions of 29.07.2026, 16.09.2026, 04.11.2026).
   - Figures in force for tax year 2026: CBU refinancing rate = 14.0 % (`1400` bp); 100 % rate =
     14.0 % (`1400` bp); 50 % rate (ground `3²`) = 7.0 % (`700` bp); 0 % rate (grounds `1`, `2`,
     qualifying `3³`, `7`) = 0 % (`0` bp).

## Provision conditions
- Ground under art. 100(2) / art. 100(4): modelled via `ground`.
- Interest multiplier (0 %, 50 %, 100 % of CBU refinancing rate) per art. 100(5)-(6): modelled.
- Art. 98(1)(1)-(4) and art. 98(5) exclusions: input flag `excludedArt98`.
- Art. 98(1)(5) high-risk taxpayer exclusion for ground `3²`: input flag `highRiskCategory`.
- Art. 101(1) ground `3²` exclusions (>50 % state-owned, subsoil user, excise producer, area
  > 1 000 m²): input flags `stateOwnedOver50`, `subsoilUser`, `exciseProducer`, `areaSqm`.
- Art. 100(2)(3³) & 100(5) conditions (prior-year income ≤ 10 000 000 000 sum, VAT & profit-tax
  payer exclusions for ≥50 % state-owned / subsoil user / excise producer, once-per-calendar-year
  0 % for 6 months): modelled / input flags `priorYearIncome`, `stateOwned50OrMore`, `subsoilUser`,
  `exciseProducer`, `usedOnceThisYear`.
- Art. 100(3) principal cap (net assets for legal entities; non-exempt property for individuals on
  grounds `1`, `3`-`6`): modelled when `netAssets` / `seizableProperty` is supplied.
- Art. 101(10) principal cap for ground `3¹` (≤ 50 % of taxes paid in last 3 years): modelled when
  `paidTaxesLast3Years` is supplied.
- Procedural filing deadlines (3-month notification for `3²`, 1-month for `3³`), collateral/guarantee
  requirements, and authority approval under art. 99/101: not modelled (assumed satisfied when a
  deferral record is provided).
- Tax-type restrictions (e.g., art. 99(1) withholding exclusions; art. 101(1) limiting `3²` to
  property and land taxes under art. 17(1)(7)-(8)): not modelled separately; `amount` is taken as
  the qualifying deferred/installment tax debt.

## Input keys (`company.taxDeferrals` for companies, or top-level `taxDeferrals`)
Each item is a JSON object:
- `amount` (Int, UZS): deferred or installment tax debt principal (> 0).
- `ground` (String): `"1"`, `"2"`, `"3"`, `"3_1"` (`"3.1"`, `"3^1"`, `"3¹"`), `"3_2"` (`"3.2"`,
  `"3^2"`, `"3²"`), `"3_3"` (`"3.3"`, `"3^3"`, `"3³"`), `"4"`, `"5"`, `"6"`, `"7"`, `"part4"`
  (`"part_4"`, `"audit"`).
- `days` (Nat, optional): deferral/installment duration in calendar days (365-day year in 2026);
  takes precedence over `months` when > 0.
- `months` (Nat, optional): duration in months (`months / 12` of a year); if neither `days` nor
  `months` is positive, defaults to 1 full year (365 days / 12 months).
- `installment` (Bool, optional, default `false`): if `true` and `months > 0` (with `days == 0`),
  computes interest on equal monthly declining principal (`amount * rate * (months + 1) / 24`);
  otherwise computes simple interest on `amount` over the specified period.
- `refinancingRateBp` (Int, optional, default `1400`): CBU refinancing rate in basis points
  (default = 2026 official rate, 14.00 %).
- Optional eligibility/cap flags: `excludedArt98`, `highRiskCategory`, `stateOwnedOver50`,
  `stateOwned50OrMore`, `subsoilUser`, `exciseProducer`, `areaSqm`, `priorYearIncome`,
  `usedOnceThisYear` (default `true`), `netAssets`, `seizableProperty`, `paidTaxesLast3Years`.
-/

namespace UzGlobal.Y2026.Req55DeferralInterest
open TaxKernel TaxKernel.Global

/-- Official 2026 CBU refinancing (policy) rate in basis points: 14.00 % (cbu.uz, effective from
24.03.2025 and maintained throughout 2026). -/
def cbuRate2026Bp : Int := 1400

/-- Statutory prior-year aggregate income ceiling for ground `3³` (art. 100(2)(3³)): 10 billion sum. -/
def ground33IncomeCap : Int := 10000000000

/-- Statutory minimum area (> 1 000 m²) for ground `3²` (art. 101(1)). -/
def ground32MinAreaSqm : Nat := 1000

inductive Ground where
  | g1     -- art. 100(2)(1): force majeure / disaster -> 0 %
  | g2     -- art. 100(2)(2): budget / state-order payment delay -> 0 %
  | g3     -- art. 100(2)(3): threat of insolvency signs -> 100 % CBU
  | g3_1   -- art. 100(2)(3¹): >3 yrs timely taxpayer -> 100 % CBU
  | g3_2   -- art. 100(2)(3²): >1 000 m² property/land acquisition -> 50 % CBU
  | g3_3   -- art. 100(2)(3³): ≤10 B prior-year income -> 0 % (6 mos, once/yr)
  | g4     -- art. 100(2)(4): individual's property situation -> 100 % CBU
  | g5     -- art. 100(2)(5): seasonal production/sales -> 100 % CBU
  | g6     -- art. 100(2)(6): customs-border taxes -> 100 % CBU
  | g7     -- art. 100(2)(7): judicial sanation / external management (art. 97(13)) -> 0 %
  | part4  -- art. 100(4): 6-month audit/sanction installments (ЎРҚ-1108, eff. 2026-01-01) -> 100 % CBU
  deriving DecidableEq, Repr

def parseGround (s : String) : Option Ground :=
  match s.trimAscii.toString.toLower with
  | "1" => some .g1
  | "2" => some .g2
  | "3" => some .g3
  | "3_1" | "3.1" | "3^1" | "3¹" => some .g3_1
  | "3_2" | "3.2" | "3^2" | "3²" => some .g3_2
  | "3_3" | "3.3" | "3^3" | "3³" => some .g3_3
  | "4" => some .g4
  | "5" => some .g5
  | "6" => some .g6
  | "7" => some .g7
  | "part4" | "part_4" | "audit" => some .part4
  | _ => none

def Ground.label : Ground → String
  | .g1 => "art. 100(2)(1)"
  | .g2 => "art. 100(2)(2)"
  | .g3 => "art. 100(2)(3)"
  | .g3_1 => "art. 100(2)(3¹)"
  | .g3_2 => "art. 100(2)(3²)"
  | .g3_3 => "art. 100(2)(3³)"
  | .g4 => "art. 100(2)(4)"
  | .g5 => "art. 100(2)(5)"
  | .g6 => "art. 100(2)(6)"
  | .g7 => "art. 100(2)(7)"
  | .part4 => "art. 100(4)"

/-- Share of the CBU refinancing rate (in percent: 0, 50, or 100) per art. 100 parts 5-6. -/
def Ground.ratePct : Ground → Int
  | .g1 | .g2 | .g3_3 | .g7 => 0
  | .g3_2 => 50
  | .g3 | .g3_1 | .g4 | .g5 | .g6 | .part4 => 100

def boolFieldDefault (j : Lean.Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

/-- Read `taxDeferrals` from `company` when entity is company, falling back to top-level `taxDeferrals`. -/
def items (g : CanonGlobal) : List Lean.Json :=
  let fromCo := if g.entity == .company then (TaxKernel.K.«taxDeferrals».arr (cj g)).toList else []
  if !fromCo.isEmpty then fromCo else (TaxKernel.K.«taxDeferrals».arr g.raw).toList

/-- Eligibility check per arts. 98, 100(2)(3²)-(3³), 100(5), and 101(1). Returns `none` if eligible,
or `some reason` if disqualified. -/
def disqualifier (g : CanonGlobal) (j : Lean.Json) (gr : Ground) : Option String :=
  if TaxKernel.K.«excludedArt98».bool j then
    some "art. 98 exclusion applies (tax deferral/installment barred)"
  else
    match gr with
    | .g3_2 =>
      if TaxKernel.K.«highRiskCategory».bool j then
        some "art. 98(1)(5): high-risk category excluded from art. 100(2)(3²) deferral"
      else if TaxKernel.K.«stateOwnedOver50».bool j || TaxKernel.K.«subsoilUser».bool j || TaxKernel.K.«exciseProducer».bool j then
        some "art. 101(1): >50 % state-owned entities, subsoil users, and excise producers excluded from art. 100(2)(3²) deferral"
      else if TaxKernel.K.«areaSqm».has j && TaxKernel.K.«areaSqm».nat j ≤ ground32MinAreaSqm then
        some "art. 101(1): art. 100(2)(3²) deferral requires land/buildings/structures > 1 000 m²"
      else none
    | .g3_3 =>
      let priorInc :=
        if TaxKernel.K.«priorYearIncome».has j then pos (TaxKernel.K.«priorYearIncome».int j)
        else if g.entity == .company then pos g.company.turnover
        else 0
      if priorInc > ground33IncomeCap then
        some "art. 100(2)(3³): prior-year aggregate income exceeds 10 000 000 000 sum"
      else if TaxKernel.K.«stateOwned50OrMore».bool j || TaxKernel.K.«stateOwnedOver50».bool j || TaxKernel.K.«subsoilUser».bool j || TaxKernel.K.«exciseProducer».bool j then
        some "art. 100(2)(3³): ≥50 % state-owned entities, subsoil users, and excise producers excluded"
      else if !boolFieldDefault j "usedOnceThisYear" true then
        some "art. 100(5): 0 % rate for art. 100(2)(3³) applies only when used once in a calendar year"
      else none
    | _ => none

/-- Eligible deferred principal after optional statutory caps (art. 100(3) and art. 101(10)). -/
def eligiblePrincipal (g : CanonGlobal) (j : Lean.Json) (gr : Ground) : Int :=
  let raw := pos (TaxKernel.K.«amount».int j)
  if raw == 0 then 0 else
  match gr with
  | .g1 | .g3 | .g4 | .g5 | .g6 =>
    let capCo := pos (TaxKernel.K.«netAssets».int j)
    let capInd := pos (TaxKernel.K.«seizableProperty».int j)
    let cap := if g.entity == .company then capCo else capInd
    if cap > 0 then min raw cap else raw
  | .g3_1 =>
    let paid3 := pos (TaxKernel.K.«paidTaxesLast3Years».int j)
    if paid3 > 0 then min raw (divR .down paid3 2) else raw
  | _ => raw

/-- Effective annual interest rate in basis points (0, 50 %, or 100 % of CBU refinancing rate). -/
def effectiveRateBp (j : Lean.Json) (gr : Ground) : Int :=
  let cb := max 0 (TaxKernel.K.«refinancingRateBp».int j cbuRate2026Bp)
  divR .down (cb * gr.ratePct) 100

/-- Accrued deferral/installment interest in UZS (rounded down to whole soums). -/
def interestDue (g : CanonGlobal) (j : Lean.Json) : Int :=
  match parseGround (TaxKernel.K.«ground».str j) with
  | none => 0
  | some gr =>
    if (disqualifier g j gr).isSome then 0 else
    let p := eligiblePrincipal g j gr
    let rBp := effectiveRateBp j gr
    if p ≤ 0 || rBp ≤ 0 then 0 else
    let days := TaxKernel.K.«days».nat j
    let months := TaxKernel.K.«months».nat j
    let inst := TaxKernel.K.«installment».bool j
    if days > 0 then
      divR .down (p * rBp * Int.ofNat days) (10000 * 365)
    else if months > 0 then
      if inst then
        -- Equal monthly installments of principal over `months` months: average balance = (n+1)/(2n)
        -- over n/12 years => factor (n + 1) / 24.
        divR .down (p * rBp * Int.ofNat (months + 1)) (10000 * 24)
      else
        divR .down (p * rBp * Int.ofNat months) (10000 * 12)
    else
      divR .down (p * rBp) 10000

def chargeName : String := "Проценты за отсрочку или рассрочку по уплате налогов (ст. 100)"

def statuteNote (gr : Ground) (rBp : Int) : String :=
  match gr with
  | .g3_2 =>
    s!"Налоговый кодекс РУз ст. 100 ч. 2 п. 3², ч. 6 (50 % ставки рефинансирования ЦБ РУз = {rBp} б.п.; узбекский текст, в русском тексте опечатка «п. 32»)"
  | .part4 =>
    s!"Налоговый кодекс РУз ст. 100 ч. 4 (ЗРУ-1108 от 25.12.2025, с 01.01.2026), ч. 6 (100 % ставки рефинансирования ЦБ РУз = {rBp} б.п.)"
  | _ =>
    s!"Налоговый кодекс РУз ст. 100 {gr.label}, ч. 6 ({gr.ratePct} % ставки рефинансирования ЦБ РУз = {rBp} б.п.)"

def charges (g : CanonGlobal) : List Charge :=
  (items g).zipIdx.filterMap fun (j, i) =>
    match parseGround (TaxKernel.K.«ground».str j) with
    | none => none
    | some gr =>
      let due := interestDue g j
      if due == 0 then none else
      let p := eligiblePrincipal g j gr
      let rBp := effectiveRateBp j gr
      some (flatCharge .other chargeName due (event := s!"tax deferral {i + 1} ({gr.label})") (base := p)
        (statute := statuteNote gr rBp))

def family : Family :=
  { name := "6000 Проценты за отсрочку/рассрочку налогов ст. 100 (2026)", covers := [],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  (items g).zipIdx.filterMap fun (j, i) =>
    match parseGround (TaxKernel.K.«ground».str j) with
    | none =>
      some s!"6000 ст. 100 (item {i + 1}): unknown or missing ground '{TaxKernel.K.«ground».str j}'"
    | some gr =>
      match disqualifier g j gr with
      | some why => some s!"6000 ст. 100 (item {i + 1}, {gr.label}): {why}"
      | none =>
        if gr == .g3_2 then
          some s!"6000 ст. 100 (item {i + 1}, art. 100(2)(3²)): 50 % CBU rate applied per official Uzbek text (lex.uz/docs/4674902); Russian text misprints 'п. 32'"
        else none

-- Unit checks (2026 official CBU rate = 14.0 % = 1400 bp)
private def testCo : CanonGlobal :=
  { id := "t", entity := .company,
    company := { turnover := 10000000000, profit := 1000000000 },
    household := { id := "t" } }

-- 1 B UZS deferred for 1 year:
--   ground 3 / 3_1 / part4 -> 100 % of 14.0 % = 140 000 000 UZS
--   ground 3_2             ->  50 % of 14.0 % =  70 000 000 UZS (7.00 pp swing = 70 000 000 UZS/yr)
--   ground 1 / 2 / 3_3 / 7 ->   0 %           =           0 UZS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3")]) == 140000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_1")]) == 140000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "part4")]) == 140000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2")]) == 70000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "1")]) == 0
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "2")]) == 0
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_3")]) == 0
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "7")]) == 0

-- 6-month deferral under ground 3_2 (art. 101(1)): 1 B * 7 % * 6/12 = 35 000 000 UZS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2"), ("months", Lean.toJson (6 : Nat))]) == 35000000

-- 6 equal monthly installments under art. 100(4): 1 B * 14 % * 7/24 = 40 833 333 UZS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "part4"), ("months", Lean.toJson (6 : Nat)), ("installment", Lean.toJson true)]) == 40833333

-- Override CBU rate to 13.5 % (1350 bp): 100 % = 135 000 000, 50 % = 67 500 000 (6.75 pp swing)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3"), ("refinancingRateBp", Lean.toJson (1350 : Int))]) == 135000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2"), ("refinancingRateBp", Lean.toJson (1350 : Int))]) == 67500000

-- Exclusions & caps: high-risk or ≤ 1 000 m² disqualifies 3_2; art. 101(10) caps 3_1 at 50 % of 3-yr paid taxes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2"), ("highRiskCategory", Lean.toJson true)]) == 0
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2"), ("areaSqm", Lean.toJson (1000 : Nat))]) == 0
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_2"), ("areaSqm", Lean.toJson (1001 : Nat))]) == 70000000
#guard interestDue testCo (Lean.Json.mkObj [("amount", Lean.toJson (1000000000 : Int)), ("ground", Lean.toJson "3_1"), ("paidTaxesLast3Years", Lean.toJson (800000000 : Int))]) == 56000000

end UzGlobal.Y2026.Req55DeferralInterest

-- B6 statute tests: begin (sum; expected values from the anchored cap (UzGlobal/Anchors.lean) and the quoted Tax Code article; not the model's output)
/- Tax Code art. 100 (2) (3³): the 0 % deferral is open to a taxpayer whose prior-year aggregate income does not exceed
   10 000 000 000 sum: 10 000 000 000 eligible, 10 000 000 001 disqualified. -/
-- provenance: statute (Tax Code art. 100 (2) (3³), via anchor anchor_UzGlobal_Y2026_Req55DeferralInterest_ground33IncomeCap)
#guard (UzGlobal.Y2026.Req55DeferralInterest.disqualifier { id := "u", year := 2026, household := default } (Lean.Json.mkObj [("priorYearIncome", 10000000000)]) .g3_3).isNone
#guard (UzGlobal.Y2026.Req55DeferralInterest.disqualifier { id := "u", year := 2026, household := default } (Lean.Json.mkObj [("priorYearIncome", 10000000001)]) .g3_3).isSome
-- B6 statute tests: end
