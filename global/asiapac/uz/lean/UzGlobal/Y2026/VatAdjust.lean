import UzGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Uzbekistan 2026: VAT adjustment on a change of use of fixed assets, real estate and intangibles (Tax Code art. 270)

Model fix by (30 Nov 2026) for the tax-code search's UZ row (`modelfix/REQUESTS.tsv`). Tax year 2026
only (wired into `UzGlobal.Y2026.plan` as an extra family).

Source: Налоговый кодекс Республики Узбекистан of 30.12.2019 No. ЗРУ-599, Russian text as in force
(lex.uz/ru/docs/4674893; held copy `global/y2026/workB/fetch/uz/tc.html.txt`, read 30 Nov 2026), art. 270:
* part 1-2: VAT credited on the objects of art. 266 parts 3-4 is restored when the object is later used as art. 267
  provides (for exempt supplies), "за исключением объектов, которые полностью амортизированы или с момента ввода в
  эксплуатацию которых прошло более 10 лет"; the amount is the VAT credited "пропорционально их балансовой
  (остаточной) стоимости на дату такой корректировки (без учета переоценки)";
* part 4-5: "Сумма налога, не принятая к зачету по объектам, указанным в пункте 1 части первой статьи 267 ..., подлежит
  зачету, если в дальнейшем такие объекты используются налогоплательщиком для целей, указанных в пункте 1 части первой
  статьи 266", with the same exceptions; the amount is the VAT included in the cost, in proportion to the residual book
  value (which includes that VAT) on the date of the adjustment;
* part 7-8: mixed use: the restored (part 7) or non-creditable (part 8) part is the share of exempt supplies in total
  supplies for the calendar year to date.
The official Uzbek texts of part 4 (lex.uz/uz/docs/4674902) swap the references (art. 266 and art. 267), which would
leave the part without object; the model follows the Russian text's rule and says so in its note.

## Input (company object)
`vatPayer` (bool; otherwise turnover above the 1 000 000 000 sum threshold of art. 461 makes the company a VAT payer),
`vatChangeOfUse`: [{`direction`: "toTaxable" (part 4-5) | "toExempt" (part 1-2), `vat` (VAT originally credited, or
included in the cost), `cost` (book value at commissioning, on the same VAT basis), `residual` (residual book value on
the date of the change, without revaluation), `exemptShareBp` (share of exempt supplies, bp; default 0 for toTaxable,
10000 for toExempt), `fullyDepreciated` (bool), `yearsInService` (whole years since commissioning)}].
-/

namespace UzGlobal.Y2026.VatAdjust
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def items (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«vatChangeOfUse».arr (cj g)).toList

/-- Fully depreciated or more than 10 years in service: no adjustment (art. 270 parts 1 and 4). -/
def outOfScope (j : Lean.Json) : Bool := TaxKernel.K.«fullyDepreciated».bool j || decide (TaxKernel.K.«yearsInService».nat j > 10)

/-- The VAT on the residual value: VAT x residual / cost (art. 270 parts 2 and 5). -/
def residualVat (j : Lean.Json) : Int :=
  let c := pos (TaxKernel.K.«cost».int j)
  if c == 0 then 0 else divR .down (pos (TaxKernel.K.«vat».int j) * min (pos (TaxKernel.K.«residual».int j)) c) c

/-- Signed adjustment: a re-credit (negative) on a move to taxable use, a restoration (positive) on a move to exempt
use; mixed use by the exempt share (parts 7-8). -/
def adjustment (j : Lean.Json) : Int :=
  if outOfScope j then 0 else
  let toTaxable := TaxKernel.K.«direction».str j != "toExempt"
  let sh := max 0 (min 10000 (TaxKernel.K.«exemptShareBp».int j (if toTaxable then 0 else 10000)))
  let v := residualVat j
  if toTaxable then -(divR .down (v * (10000 - sh)) 10000) else divR .down (v * sh) 10000

def name : String := "НДС: корректировка при изменении использования объектов (ст. 270)"

/-- A VAT payer: turnover above the art. 461 threshold (the model's VAT test), or `vatPayer: true` (voluntary). -/
def payer (g : CanonGlobal) : Bool :=
  decide (UzGlobal.Consumption.vat.threshold < g.company.turnover) || TaxKernel.K.«vatPayer».bool (cj g)

def charges (g : CanonGlobal) : List Charge :=
  if !payer g then [] else
  (items g).zipIdx.filterMap fun (j, i) =>
    let a := adjustment j
    if a == 0 then none else
    some (flatCharge .vat name a (event := s!"change of use {i + 1}") (base := residualVat j)
      (statute := if a < 0 then "Налоговый кодекс РУз ст. 270 ч. 4-5, 8 (зачет ранее не принятого НДС пропорционально остаточной стоимости; русский текст)"
        else "Налоговый кодекс РУз ст. 270 ч. 1-2, 7 (восстановление НДС пропорционально остаточной стоимости)"))

def family : Family :=
  { name := "5111 НДС корректировка ст. 270 (2026)", covers := [],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  (if !(items g).isEmpty && !payer g then
    ["5111 НДС ст. 270: not a VAT payer (turnover not above the ст. 461 threshold of 1 000 000 000 sum, no vatPayer input): no adjustment"] else []) ++
  (if (items g).any (fun j => TaxKernel.K.«direction».str j != "toExempt" && !outOfScope j) then
    ["5111 НДС ст. 270 ч. 4: re-credit modelled on the Russian text (objects of ст. 267 ч. 1 п. 1 later used for ст. 266 ч. 1 п. 1); the official Uzbek text swaps the two references"] else [])
  ++ (if (items g).any outOfScope then
    ["5111 НДС ст. 270: fully depreciated objects or objects more than 10 years in service take no adjustment"] else [])

-- 120 m VAT in a cost of 1 120 m, residual 560 m: 60 m re-credited; 30 % exempt share: 42 m; 11 years: nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard adjustment (Lean.Json.mkObj [("vat", Lean.toJson (120000000 : Int)), ("cost", Lean.toJson (1120000000 : Int)), ("residual", Lean.toJson (560000000 : Int))]) == -60000000
#guard adjustment (Lean.Json.mkObj [("vat", Lean.toJson (120000000 : Int)), ("cost", Lean.toJson (1120000000 : Int)), ("residual", Lean.toJson (560000000 : Int)), ("exemptShareBp", Lean.toJson (3000 : Int))]) == -42000000
#guard adjustment (Lean.Json.mkObj [("vat", Lean.toJson (120000000 : Int)), ("cost", Lean.toJson (1120000000 : Int)), ("residual", Lean.toJson (560000000 : Int)), ("yearsInService", Lean.toJson (11 : Nat))]) == 0
#guard adjustment (Lean.Json.mkObj [("direction", Lean.toJson "toExempt"), ("vat", Lean.toJson (120000000 : Int)), ("cost", Lean.toJson (1000000000 : Int)), ("residual", Lean.toJson (250000000 : Int))]) == 30000000

end UzGlobal.Y2026.VatAdjust
