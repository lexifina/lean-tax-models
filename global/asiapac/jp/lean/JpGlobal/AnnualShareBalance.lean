import JpGlobal.Capital
import TaxKernel.Global2.MultiYear
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead
import JpGlobal.FamilyIds

/-!
Japan: a verified ordinary annual share balance that is nonpositive.
租税特別措置法37-10(1),37-11(1): 「他の所得と区分し、その年中」.
租税特別措置法施行令25-8(1),25-9(1): 「金額の合計額とする」;
class losses are deducted 「当該損失の金額が生じた年において」.
地方税法附則35-2(1),(5),35-2-2(1),(5) and its Order附則18/18-2(1),(5)
calculate the preceding calendar year's separate fiscal share basket. The
ordinary remaining aggregate loss is treated as not arising for other income.
Official original URLs, enforcement dates, hashes and the complete conditions:
cover/SG1/JP_local_ministerial_sources_20261127_2205/SOURCE_CONDITIONS.md.
Both actual calendar-year modules are wrapped. Local assessment is the following
year:2026 for2025income;2027 for2026income under the published scheduled text.
No rate is changed. Positive annual income needs its income-total/deduction
integration; this layer supports only nonpositive complete ordinary balances.
The evidence record is absent by default. Fiscal amounts, owner, classification,
taxable accounts, full-year residence, returns and no special basis/loss/dividend
history must be verified. Unknown or conflicting records preserve the model.
-/
namespace JpGlobal.AnnualShareBalance
open Lean TaxKernel TaxKernel.Global

def integer (j : Json) (key : String) (missing : Option Int := none) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int) ^ n.exponent
    if n.mantissa % den == 0 then some (n.mantissa / den) else none
  | _ => none

def verified (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .ok (.bool true) => true
  | _ => false

def absent (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | _ => false

def sameYear (j : Json) (y : Int) : Bool :=
  integer j "year" (some y) == some y

def sameDateOrAbsent (j : Json) (date : String) : Bool :=
  absent j "date" || TaxKernel.K.«date».str j == date

def required : List String :=
  ["completeCalendarYearLedgerVerified", "sameBeneficialOwnerVerified",
   "ordinaryCapitalIncomeVerified", "statutoryInstrumentClassVerified",
   "fiscalAmountsAndExpensesVerified", "fullYearJapaneseResidenceVerified",
   "localJanuary1ResidenceVerified", "localIncomeTaxLiabilityVerified",
   "nationalAnnualReturnAndStatementVerified", "localAnnualReturnAndStatementVerified",
   "noExemptOrWithholdingFinalAccountsVerified", "noSpecialShareBasisHistoryVerified",
   "noEmploymentShareOrIssuerActionsVerified", "noOtherShareIncomeVerified",
   "noShareAmountsInOtherInputsVerified", "noListedDividendOffsetVerified",
   "noPriorShareLossBalanceVerified", "noDepartureOrPartialYearStatusVerified"]

def fiscalDisposal (j : Json) (d : Disposal) (kind : String) (year : Int) : Bool :=
  let date := TaxKernel.K.«date».str j
  let listedOK := absent j "listed" ||
    (match j.getObjVal? TaxKernel.K.«listed».name with
     | .ok (.bool b) => b == (kind == "listedShares")
     | _ => false)
  TaxKernel.K.«kind».str j == kind && integer j "person" == some 0 && d.person == 0 &&
  validDate date && (date.take 4).toString == toString year &&
  integer j "proceeds" == some d.proceeds && integer j "cost" == some d.cost &&
  integer j "costs" (some 0) == some d.costs &&
  d.proceeds >= 0 && d.cost >= 0 && d.costs >= 0 &&
  integer j "indexBp" (some 10000) == some 10000 && d.indexBp == 10000 && listedOK

def profile (g : CanonGlobal) : Option (CanonGlobal × String) := do
  let e := g.raw.getObjValD TaxKernel.K.«jpAnnualShareBalance».name
  let h := g.raw.getObjValD TaxKernel.K.«household».name
  let adults := TaxKernel.K.«adults».arr h
  let adult := adults.getD 0 Json.null
  let year ← integer g.raw "year"
  let kind := TaxKernel.K.«instrumentClass».str e
  let assetKind := if kind == "listedShares" then AssetKind.listedShares else AssetKind.unlistedShares
  let endDate := s!"{year}-12-31"
  let rawDisposals := (TaxKernel.K.«disposals».arr g.raw).toList
  let balance := (g.disposals.map Disposal.gain).foldl (· + ·) 0
  if g.entity != .household || (year != 2025 && year != 2026) ||
      (g.year : Int) != year || integer e "taxYear" != some year ||
      integer e "localAssessmentYear" != some (year + 1) || integer e "person" != some 0 ||
      TaxKernel.K.«scope».str e != "ordinaryCapitalNonPositive" ||
      !["listedShares", "unlistedShares"].contains kind ||
      TaxKernel.K.«periodStart».str e != s!"{year}-01-01" || TaxKernel.K.«periodEnd».str e != endDate ||
      integer e "annualFiscalBalance" != some balance || balance > 0 ||
      integer e "disposalCount" != some (g.disposals.length : Int) ||
      TaxKernel.K.«prefecture».str e == "" || TaxKernel.K.«municipality».str e == "" ||
      !(required.all (verified e)) || !absent g.raw "company" ||
      g.household.adults.length != 1 || adults.size != 1 || !verified adult "resident" ||
      TaxKernel.K.«jpGains».str h != "declared" ||
      !absent adult "departureDate" || !sameYear h year || !sameYear adult year ||
      !sameDateOrAbsent g.raw endDate || !sameDateOrAbsent h endDate ||
      !sameDateOrAbsent adult endDate ||
      !([g.raw, h, adult].all fun j =>
        ["capitalGains", "dividends", "interest"].all fun key => integer j key (some 0) == some 0) ||
      !g.incomes.all (fun i => i.kind == .wages) ||
      g.disposals.length < 2 || rawDisposals.length != g.disposals.length ||
      !g.disposals.all (fun d => d.kind == assetKind) ||
      !(rawDisposals.zip g.disposals).all (fun (j, d) => fiscalDisposal j d kind year)
  then none else
    let first ← g.disposals.head?
    let annual := { first with
      proceeds := (g.disposals.map (·.proceeds)).foldl (· + ·) 0
      cost := (g.disposals.map (·.cost)).foldl (· + ·) 0
      costs := (g.disposals.map (·.costs)).foldl (· + ·) 0 }
    some ({ g with disposals := [annual] }, kind)

def citation (c : Charge) (kind : String) : String :=
  c.statute ++ (if c.level == .central then
    (if kind == "listedShares" then "; 租税特別措置法施行令25-9(1)" else "; 租税特別措置法施行令25-8(1)")
   else
    (if kind == "listedShares" then "; 地方税法施行令附則18-2(1),(5)" else "; 地方税法施行令附則18(1),(5)"))

def explanation : String :=
  "JP ordinary annual share balance: one resident adult, one verified fiscal instrument class, a complete calendar-year taxable ledger, national/local annual returns and the following local assessment year are supplied. The nonpositive annual share rate lines do not reduce wages or compute dividend offsets, prior loss carry, special share bases or collection. Positive annual balances require separate income-total and deduction integration."

def wrapFamily (f : Family) : Family :=
  if f.id != some JpGlobal.FamilyIds.fam1100CapitalGains then f else
  { f with run := fun args g p =>
      match profile g with
      | none => f.run args g p
      | some (annual, kind) => (f.run args annual p).map fun c =>
          { c with event := s!"annual share basket {g.year}", onDisposal := false, statute := citation c kind } }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g => m.unsupported args g ++
      (if (profile g).isSome then [explanation] else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end JpGlobal.AnnualShareBalance
