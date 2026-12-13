import TaxKernel.Global2.MultiYear
import QaGlobal.Corporate
import TaxKernel.Keys

/-!
Qatar, national ordinary company income tax, 2025 and 2026.
ER39/2019 art5(4)(b), original Gazette24/2019 printed38:
"عدم استنزال الخسائر الناشئة عن مصدر دخل معفى أو غير خاضع للضريبة".
This restriction is within the subsequent-year carried-loss provision.
It is not used here to infer a current-year share-loss addback.
Original Gazette printed37 supplies the paragraph4 introduction; issuing
art3, printed29, applies from the day after Gazette publication.
The original PDF, URL, date, hash, amendment scope and conditions are in
cover/SG1/QA_exempt_share_carry_20261128_133910. The Arabic consolidated
ER API is marked machine translated and is not the operative source.
Read CoM3/2023 and CoM4/2026 amendment targets do not replace art5(4).

The input classifies the entire declared prior-year lossesForward amount
as final fiscal carried losses from a share source that is exempt or
outside income tax. The classification, source entitlement and ordinary
non-special/non-minimum-tax company status must be established externally.
No ownership, residence, foreign tax, basis, source or vintage eligibility
is inferred from an amount or holding period. Mixed carried losses and
current-year transactions are outside this component. Ordinary eligible
carry and every other assessment are preserved when these facts are absent.
No new rate, capital exemption or five-year eligibility calculation is added.
-/
namespace QaGlobal.ShareLossCarry
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["qaShareLossCarryShareSourceVerified", "qaShareLossCarryExcludedSourceVerified",
   "qaShareLossCarryFinalAmountVerified", "qaShareLossCarryOrdinaryCompanyVerified",
   "qaShareLossCarryOutsideMinimumTaxVerified"]

def whole (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .error _ => some 0
  | .ok Json.null => some 0
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa % denominator == 0 then some (n.mantissa / denominator) else none
  | _ => none

def nonnegative (j : Json) (key : String) : Option Int :=
  match whole j key with
  | some n => if n >= 0 then some n else none
  | none => none

def noExtraRecords (g : CanonGlobal) : Bool :=
  g.incomes.isEmpty && g.disposals.isEmpty &&
    ["incomes", "disposals"].all (fun key =>
      match g.raw.getObjVal? key with
      | .error _ => true
      | .ok Json.null => true
      | .ok (.arr xs) => xs.isEmpty
      | _ => false)

def amount (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || !noExtraRecords g ||
      whole co "profit" != some g.company.profit ||
      nonnegative co "lossesForward" != some g.company.lossesForward ||
      g.company.lossesForward <= 0 ||
      nonnegative g.raw "exemptShareBp" != some 0 ||
      !["addBacks", "exemptIncome", "dividendsReceived"].all
        (fun k => nonnegative co k == some 0) ||
      g.company.addBacks != 0 || g.company.exemptIncome != 0 ||
      g.company.dividendsReceived != 0 then 0 else g.company.lossesForward

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«lossesForward».name (toJson (0 : Int))
  { g with company := { g.company with lossesForward := 0 }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId QaGlobal.citId  -- L057 (reviewer D11): by the id its making rule sets (was: event "year" and the tax text)

def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  let base := max 0 (g.company.profit - g.company.lossesForward)
  -- Profile guard only: reuse the existing ordinary regime without a new rate.
  match (m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity) with
  | [c] => ordinaryCharge c && c.base == g.company.profit && c.relieved == base &&
      c.credit == 0 && c.due == QaGlobal.incomeTax.citTax g.company
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  amount g > 0 && compatible m args g && compatible m args (adjusted g)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      let changed := f.run args (adjusted g) previous
      match changed.filter ordinaryCharge with
      | [replacement] => original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.any (fun k => boolField co k false) || nonnegative co "lossesForward" == some 0
    then [] else
  if qualified m args g then
    ["ER39/2019 art5(4)(b): the entire declared carried loss is verified as final fiscal loss from an exempt or untaxed share source; it is excluded from the ordinary company deduction. Actual profit, declared records and other charges preserved. Source entitlement, remaining ordinary loss eligibility and minimum-tax/special regimes are not inferred."]
  else
    ["1200 uncomputed: excluded share-source carry requires all source, final-amount, ordinary-company and outside-minimum-tax facts, the entire positive whole declared carry, no current income/disposal records or other company adjustments, and a compatible ordinary assessment. Mixed/invalid/uncertain classifications require separate fiscal treatment; no current-year loss rule is inferred."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end QaGlobal.ShareLossCarry
