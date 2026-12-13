import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import AmerCommon.Basic

/-!
Costa Rica, national ordinary company income tax, 2025 and 2026.
Ley7092 art6(d): "Estarán exentas las ganancias de capital obtenidas por
sociedades mercantiles que desarrollan una actividad lucrativa"; "afectos
a su propia actividad lucrativa, en la parte correspondiente a utilidades
no distribuidas". Original Spanish accents/full operative words, official
SINALEVI URLs, versions/dates/hashes and conditions are retained in
cover/SG1/CR_retained_profit_20261128_141304. Selected art6(d) and1bis
words match official2025versions79-82 and the previously read current83.

Only the externally verified final portion of an actual positive direct
domestic share sale attributable to undistributed profits is excluded.
The full fiscal gain is already included in ordinary fiscal profit.
Art1bis business linkage, required evidence/procedure, mercantile-company
status, source, allocation and complete ordinary/special-regime status
must be verified externally. Listing, holding, stake and a monetary amount
do not establish these facts. Foreign passive/MNE, fund, mixed, loss,
nonbusiness, indirect, valuation-adjusted and uncertain profiles are not
classified here. No new rate, indexed amount or allocation algorithm.
Actual resources, declared records and unrelated charges remain intact.
-/
namespace CrGlobal.RetainedShareIncome
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["crShareResidentOrdinaryCompanyVerified", "crShareActualDomesticLegalSaleVerified",
   "crShareBusinessAffectionVerified", "crShareUndistributedProfitAllocationVerified",
   "crShareFinalFiscalGainVerified", "crShareGainAlreadyInProfitVerified",
   "crShareCompleteOrdinaryAccountsVerified", "crShareOutsideSpecialRegimesVerified"]

def whole (j : Json) (key : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok Json.null => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def noExtraIncomes (g : CanonGlobal) : Bool :=
  g.incomes.isEmpty &&
    match g.raw.getObjVal? TaxKernel.K.«incomes».name with
    | .error _ => true
    | .ok Json.null => true
    | .ok (.arr xs) => xs.isEmpty
    | _ => false

def part (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let n := (whole co "crShareUndistributedProfitAmount" none).getD (-1)
  let gain := (whole co "crShareFinalFiscalGain" none).getD (-1)
  let ordinary := (whole co "crShareOrdinaryTaxableProfit" none).getD (-1)
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || !noExtraIncomes g ||
      n <= 0 || gain <= 0 || n > gain || ordinary < 0 ||
      whole co "profit" none != some g.company.profit ||
      g.company.profit != ordinary + gain ||
      whole g.raw "exemptShareBp" != some 0 ||
      !["addBacks", "exemptIncome", "dividendsReceived", "lossesForward",
        "interestExpense", "interestIncome"].all (fun k => whole co k == some 0) ||
      g.company.addBacks != 0 || g.company.exemptIncome != 0 ||
      g.company.dividendsReceived != 0 || g.company.lossesForward != 0 then 0 else
  match g.disposals with
  | [d] =>
    let raw := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        ["proceeds", "cost", "costs", "person", "indexBp"].all (fun k => (whole raw k).isSome) &&
        d.proceeds >= 0 && d.cost >= 0 && d.costs == 0 && d.indexBp == 10000 && d.gain == gain
    then n else 0
  | _ => 0

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let n := g.company.profit - part g
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«profit».name (toJson n)
  { g with company := { g.company with profit := n }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId AmerCommon.corpCitId  -- L057 (reviewer D11): by the id corpFamily sets (was: event "year" and the tax text)

def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  match (m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity) with
  | [c] => ordinaryCharge c && c.base == g.company.profit && c.relieved == g.company.profit && c.credit == 0
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  part g > 0 && compatible m args g && compatible m args (adjusted g)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      let changed := f.run args (adjusted g) previous
      match changed.filter ordinaryCharge with
      | [replacement] =>
        let replacement := { replacement with statute := replacement.statute ++ "; Ley7092 art6(d), art1bis: verified business-affected domestic share sale, only final gain attributable to undistributed profits excluded; complete ordinary fiscal profile;2025/2026" }
        original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.any (fun k => boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false) then [] else
  if qualified m args g then
    ["Ley7092 art6(d)/art1bis: only the verified final gain attributable to undistributed profits on this actual business-affected domestic share sale is excluded from the ordinary company assessment. Remaining gain and ordinary income remain taxable; actual resources and unrelated charges preserved. Allocation, source and qualification are externally established, not derived from stake or holding."]
  else
    ["1200 uncomputed: retained-profit share treatment requires all company/source/business-linkage/allocation/final-gain/complete-accounting/special-profile facts, one matching positive direct unlisted sale, whole final portion no greater than final gain, nonnegative separate ordinary profit and a compatible ordinary assessment. Foreign, indirect, mixed, loss, uncertain and nonbusiness profiles require separate fiscal treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CrGlobal.RetainedShareIncome
