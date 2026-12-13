import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import QaGlobal.Corporate

/-!
Qatar,national ordinary income tax,2025/2026. ITL24/2018art4(6)(c),
replaced by Law11/2022art2: "تُعفى الدخول التالية من الضريبة";
"الأرباح الرأسمالية التي يحققها مشروع قطري"; "أسهم أو حصص أو حقوق أخرى أجنبية".
The complete exemption concerns this income, not an ownership percentage.
Original Arabic Gazette2/2023printed13–14 independently read, not a
machine-translated consolidation. ER39/2019art2(5), replaced by CoM3/2023:
"أن يدفع المشروع ضريبة في الخارج على الأرباح الرأسمالية" and
"أن يستوفي المشروع، عند الاقتضاء، متطلبات النشاط الجوهري".
ITL8(1) denies expenses incurred to earn exempt income. This component
requires no such expenses already deducted. No capital-loss rule is inferred.
Law22/2024's2025minimum-tax chapter and the2026restructuring/withholding
branches are separate; this selected ordinary non-MNE/non-restructuring
profile expressly excludes them. All URLs, source versions, hashes, full
original words, annual reasoning and conditions: cover/SG1/QA_foreign_20261127/evidence.json.

Only one verified actual foreign direct-share capital sale by a resident
Qatari enterprise with foreign tax actually paid, applicable substance,
final fiscal gain already in complete ordinary accounting/fiscal profit,
no related exempt-source expenses deducted, no prior exemption/credit,
and outside minimum-tax/special regimes. Historical basis, listing, stake
and months do not establish these qualifications. Fiscal valuation must
match the declared sale result; mixed/negative/fair-value-adjusted profiles
remain outside this component. Only the existing ordinary company charge
is recomputed; actual profit/receipts and all other charges are preserved.
-/
namespace QaGlobal.ForeignShareIncome
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["qaForeignShareQatariEnterpriseVerified", "qaForeignShareCapitalDispositionVerified",
   "qaForeignShareForeignLegalShareVerified", "qaForeignShareTaxPaidAbroadVerified",
   "qaForeignShareApplicableSubstanceVerified", "qaForeignShareFinalFiscalGainVerified",
   "qaForeignShareNoExemptExpensesDeductedVerified", "qaForeignShareCompleteOrdinaryAccountsVerified",
   "qaForeignShareOutsideMinimumTaxVerified"]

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

def gain (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let amount := (nonnegativeWhole co "qaForeignShareFinalFiscalGain" none).getD (-1)
  let ordinary := (nonnegativeWhole co "qaForeignShareOrdinaryTaxableProfit" none).getD (-1)
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || amount <= 0 || ordinary < 0 ||
      !g.incomes.isEmpty || !noAdditionalIncomeRecords g ||
      !["profit", "addBacks", "exemptIncome", "dividendsReceived", "lossesForward"].all
        (fun k => (nonnegativeWhole co k).isSome) ||
      nonnegativeWhole g.raw "exemptShareBp" != some 0 ||
      g.company.addBacks != 0 || g.company.exemptIncome != 0 ||
      g.company.dividendsReceived != 0 || g.company.lossesForward != 0 ||
      g.company.profit != ordinary + amount then 0 else
  match g.disposals with
  | [d] =>
    let raw := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null
    if [.listedShares, .unlistedShares].contains d.kind && d.person == 0 &&
        ["proceeds", "cost", "costs", "person", "indexBp"].all
          (fun k => (nonnegativeWhole raw k).isSome) &&
        d.proceeds >= 0 && d.cost >= 0 && d.costs == 0 && d.indexBp == 10000 &&
        d.gain == amount then amount else 0
  | _ => 0

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let n := g.company.profit - gain g
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«profit».name (toJson n)
  { g with company := { g.company with profit := n }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId QaGlobal.citId  -- L057 (reviewer D11): by the id its making rule sets (was: event "year" and the tax text)

/-- Runtime ordinary-profile qualification; source checks are external. -/
def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) (base : Int) : Bool :=
  match (m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity) with
  | [c] => ordinaryCharge c && c.base == base && c.relieved == base && c.credit == 0
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  gain g > 0 && compatible m args g g.company.profit &&
    compatible m args (adjusted g) (g.company.profit - gain g)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      let changed := f.run args (adjusted g) previous
      match changed.filter ordinaryCharge with
      | [replacement] =>
        let replacement := { replacement with statute := "ITL24/2018 art9 ordinary income; art4(6)(c)/Law11/2022art2 qualifying foreign capital income; ER39/2019art2(5)/CoM3/2023 foreign tax actually paid/applicable substance; no exempt-source expenses deducted underITL8(1); verified ordinary profile outside minimum-tax/special regimes;2025/2026" }
        original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year ||
      !facts.any (fun k => boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false) then [] else
  if qualified m args g then
    ["Foreign-share capital income: verified Qatari enterprise, actual foreign direct-share capital sale, foreign tax actually paid and applicable substance; complete final fiscal gain already in profit and no exempt-source expenses deducted. ITL4(6)(c)/ER2(5) excludes that income from the existing ordinary charge. Profit/receipts/other charges preserved; minimum-tax, restructuring and special regimes outside this profile."]
  else
    ["1200 uncomputed: foreign-share relief requires all verified enterprise/residence, actual foreign capital-sale, tax-paid/substance, final fiscal-gain, no-deducted-exempt-expense, complete-accounting and outside-minimum-tax facts, one matching positive share sale and a compatible ordinary company assessment. Stake/listing/holding alone do not qualify; loss, mixed, valuation-adjusted and special cases need separate treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end QaGlobal.ForeignShareIncome
