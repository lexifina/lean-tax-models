import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.Corporate

/-!
Colombia, national income tax,2025/2026. ET153, Law49/1990 art4:
"La pérdida proveniente de la enajenación de las acciones o cuotas de
interés social no será deducible." Law49 art83 starts at publication.
Law1607/2012 art128 adds a separate fiduciary-rights paragraph, without
changing the direct-share prohibition. DIAN's current official vigencia
notes identify only those changes; its2023Concept5272 and2026Concept16671
confirm the prohibition. No annual indexed amount or new rate is used.
ET300 separates fixed-asset gains held for at least two actual years;
ET311/312 govern occasional losses separately. This component covers only
verified ordinary-income direct shares held less than two actual years.
Source URLs, original words, versions, hashes, annual reasoning, conditions
and remaining source gaps: cover/SG1/CO_loss_20261127/evidence.json.

One actual domestic direct-share sale, a verified fiscal loss already in
nonnegative accounting profit, no prior add-back, complete ordinary fiscal
accounts with zero other adjustments/dividends/carried losses. Fiscal cost
and expenses are final COP amounts; foreign-exchange loss, fiduciary/ETF
rights, occasional losses, mixed sales, special rates/credits and general
minimum-tax accounting profiles are outside this component. Only the
existing ordinary company income-tax charge is recomputed; company profit,
receipts and all other charges remain unchanged. Missing facts are neutral.
-/
namespace CoGlobal.ShareLoss
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["coShareLossResidentOrdinaryCompanyVerified", "coShareLossLegalShareVerified",
   "coShareLossOrdinaryIncomeVerified", "coShareLossFiscalBasisVerified",
   "coShareLossIncludedInProfitVerified", "coShareLossNotPreviouslyAddedBackVerified",
   "coShareLossCompleteAccountsVerified"]

def nonnegativeWhole (j : Json) (key : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok Json.null => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def noAdditionalIncomeRecords (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def loss (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let ordinary := (nonnegativeWhole co "coShareLossOrdinaryFiscalProfit" none).getD (-1)
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || ordinary < 0 || g.company.profit < 0 ||
      !g.incomes.isEmpty || !noAdditionalIncomeRecords g ||
      !["profit", "addBacks", "exemptIncome", "dividendsReceived", "lossesForward"].all
        (fun k => (nonnegativeWhole co k).isSome) ||
      !(TaxKernel.K.«disposals».arr g.raw).all (fun j =>
        ["proceeds", "cost", "costs", "heldMonths", "person", "indexBp"].all
          (fun k => (nonnegativeWhole j k).isSome)) ||
      g.company.addBacks != 0 || g.company.exemptIncome != 0 ||
      g.company.dividendsReceived != 0 || g.company.lossesForward != 0 then 0 else
  match g.disposals with
  | [d] =>
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        d.heldMonths > 0 && d.heldMonths < 24 && d.proceeds >= 0 &&
        d.cost >= 0 && d.costs >= 0 && d.indexBp == 10000 && d.gain < 0 &&
        g.company.profit - d.gain == ordinary then -d.gain else 0
  | _ => 0

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let n := loss g
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«addBacks».name (toJson (g.company.addBacks + n))
  { g with company := { g.company with addBacks := g.company.addBacks + n }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId CoGlobal.Corporate.citId  -- L057 (reviewer D11): by the id its making rule sets (was: event "year" and the tax text)

/-- Runtime profile qualification; independent source checks are external. -/
def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) (base : Int) : Bool :=
  match (m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity) with
  | [c] => ordinaryCharge c && c.base == base && c.relieved == base && c.credit == 0
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  loss g > 0 && compatible m args g g.company.profit &&
    compatible m args (adjusted g) (g.company.profit + loss g)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      let changed := f.run args (adjusted g) previous
      match changed.filter ordinaryCharge with
      | [replacement] => original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year ||
      !facts.any (fun k => boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false) then [] else
  if qualified m args g then
    ["Ordinary company share loss: verified direct domestic shares held less than two actual years, final COP fiscal basis/expenses, loss already in complete nonnegative accounting profit and not previously added back. ET153 excludes the loss from the ordinary deduction; only the existing ordinary company charge is recomputed. Actual profit, receipts and other charges remain unchanged."]
  else
    ["1200 uncomputed: declared ordinary share loss requires one actual direct-share sale, verified fiscal basis/expenses and ordinary classification, complete nonnegative accounting profit, zero prior add-back/other adjustments/dividends/carried losses and a compatible ordinary company assessment. Occasional, fiduciary/ETF, foreign-exchange, mixed or special-accounting cases require separate treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CoGlobal.ShareLoss
