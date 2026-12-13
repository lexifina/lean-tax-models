import EgGlobal.Model
import EgGlobal.Y2026.Property
import EgGlobal.Y2026.Pit
import EgGlobal.Y2026.Consumption
import EgGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Egypt: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/eg.json` (Laws 149/2026, 151/2026, 157/2025). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/eg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (B): SI contribution wage 2,700-16,700 (NOSI notice); arts. 7-8 unchanged | `Y2026.Pit` |
| 5111 VAT, 5121 table tax | changed: cigarette limits 60.21 / 86.55 from 5/11/2026; VAT 14 %, soft drinks 8 % kept | `Y2026.Consumption` |
| 1200 corporate | unchanged (B) |
| 2200 employer | changed (B): contribution wage up to 16,700 a month | `Y2026.Social` |
| 4100 property | unknown |
-/

namespace EgGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Law 153/2026 art. 1, replacing Stamp Tax Law art. 83 bis: «عدا وثائق الاستثمار المقيدة بالبورصة».
On the Egypt key, an ordinary listedShares record denotes EGX stock unless a different listing is supplied. -/
private def egxShare (trade : Lean.Json) : Bool :=
  let venue := TaxKernel.K.«exchange».str trade
  let domestic := if venue.isEmpty then !TaxKernel.K.«foreign».bool trade && TaxKernel.K.«domestic».bool trade true else venue == "EGX"
  TaxKernel.K.«kind».str trade == "listedShares" && TaxKernel.K.«listedOnEGX».bool trade domestic &&
    TaxKernel.K.«listed».bool trade true && !TaxKernel.K.«fundCertificate».bool trade && !TaxKernel.K.«approvedMarketMaker».bool trade

private def shareStampSide (entity : CanonGlobal) (selling : Bool) : List Charge :=
  let records := arrField entity.raw (if selling then "disposals" else "purchases")
  records.toList.zipIdx.filterMap fun (trade, index) => do
    guard (egxShare trade)
    let date := TaxKernel.K.«date».str trade (TaxKernel.K.«date».str entity.raw)
    let tradeDay ← dateKey? date
    -- Law 153/2026 art. 3: «اعتبارًا من اليوم التالي لتاريخ نشره»; Gazette published 28 July 2026.
    guard (tradeDay >= 20260729 && tradeDay <= 20261231)
    let gross := intField trade (if selling then "proceeds" else "price")
    guard (gross > 0)
    let paired := strField trade (if selling then "acquired" else "sold")
    let intraday := paired == date || TaxKernel.K.«sameDayRoundTrip».bool trade
    -- Art. 83 bis: «(٠,٥) في الألف» لكل طرف؛ «(٠,٢٥) في الألف ... في ذات اليوم»؛ «دون خصم أي تكاليف».
    let denominator : Int := if intraday then 4000 else 2000
    let event := if selling then s!"disposal {index + 1}" else s!"purchase {index + 1}"
    return charge .transactions "ضريبة الدمغة على الأوراق المالية المقيدة" gross id
      (fun amount => divR .down amount denominator) (event := event) (onDisposal := selling)
      (statute := "Stamp Tax Law 111/1980 art. 83 bis, Law 153/2026 arts. 1–3; EGX listed shares, gross consideration, taxpayer's side")

private def shareStamp : Family :=
  { name := "4400 EGX listed-share stamp", covers := [.transactions], run := fun _ entity _ =>
      let company := (entity.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
      if TaxKernel.K.«approvedMarketMaker».bool entity.raw || TaxKernel.K.«approvedMarketMaker».bool company then []
      else shareStampSide entity true ++ shareStampSide entity false }

private def shareStampNotes (entity : CanonGlobal) : List String :=
  let trades := TaxKernel.K.«disposals».arr entity.raw ++ TaxKernel.K.«purchases».arr entity.raw
  if trades.any (fun trade => egxShare trade && (dateKey? (TaxKernel.K.«date».str trade (TaxKernel.K.«date».str entity.raw))).isNone) then
    ["EGX listed-share stamp: a transaction date is needed to apply the 29 July 2026 commencement."] else []

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 الضريبة على أرباح الأشخاص الاعتبارية" =>
    .same "Income Tax Law 91/2005 art. 49 (22.5 %) not touched by Law 151/2026; Law 150/2026 (procedures) not read; no other 2026 income tax law on ETA's list (B)"
  | "5111 الضريبة على القيمة المضافة, 5121 ضريبة الجدول" => .replace EgGlobal.Y2026.consumptionFamilies26
  | "2200 social insurance (employer)" => .replace EgGlobal.Y2026.socialFamilies26
  | "4100 الضريبة على العقارات المبنية" =>
    .replace EgGlobal.Y2026.Property.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    extra := [shareStamp],
    absent := [],
    notes := ["Egypt 2026: kernel 2.10.0 dated model; family statuses in EgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun _ g => EgGlobal.Y2026.Property.notes26 g ++ EgGlobal.Y2026.socialNotes26 g ++ shareStampNotes g }

def model : GlobalModel := EgGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (EgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end EgGlobal.Y2026

namespace EgGlobal
open TaxKernel TaxKernel.Global

/-- Egypt with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end EgGlobal
