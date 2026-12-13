import CnGlobal.Corporate
import TaxKernel.Global2.MultiYear
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnGlobal.ChargeIds

/-!
China, national, Enterprise Income Tax Law (2018-12-29) arts3,5,8,16,17,53,56.
Art17: "企业在汇总计算缴纳企业所得税时，其境外营业机构的亏损不得抵减境内营业机构的盈利。"
Art53: "纳税年度自公历1月1日起至12月31日止"; art56: "以人民币计算".
Implementing Regulations art7(3): "权益性投资资产转让所得按照被投资企业所在地确定".
Official originals/hashes/versions and all conditions: cover/SG1/
CN_foreign_branch_share_loss_20261127_2038/NEW_SOURCE_READINGS.json.
EIT Law official DOCX SHA256 b466f9eecbb87527e9ce634b6a3dece08b32a0ecbd17bdbd2d5d0300523a2cfb,
https://flkoss.obs-bj2.cucloud.cn/prod/20181229/98fc324727ed43aabe2afadb384b7d42.docx
Regulations2024-12-06, effective2025-01-20, official DOCX SHA256
412c4e4ea25eea63df5d41d5de1f443b70afdcc12761c69616f8a89dd3b4d487,
https://flkoss.obs-bj2.cucloud.cn/prod/20241206/da92c8c6529e450481d55c5090433fb8.docx
Both actual2025/2026 annual modules. Only one completed June30 ordinary share
sale through the SAME resident enterprise's foreign branch, with final annual
foreign-branch loss entirely equal to the fiscal share loss, already deducted
in combined profit. Foreign issuer/source and no other foreign income/branches,
fiscal basis/currency, net loss recognition and absence of prior adjustment or
special treatment are complete external proof flags, not inferred from a country
code, raw shareGain or the historical purchase cost. No foreign subsidiary/group
loss, interim/impairment amount, other-source offset or carryforward is computed.
Only the verified foreign loss is added back for domestic profit computation.
The existing ordinary rate must remain25%: art4 "企业所得税的税率为25％".
Other tax lines, rates, prior domestic loss input and resource totals are retained.
-/
namespace CnGlobal.ForeignBranchShareLoss
open Lean TaxKernel TaxKernel.Global

def integer (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int) ^ n.exponent
    if n.mantissa % den == 0 then some (n.mantissa / den) else none
  | _ => none

def verified (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

def emptyField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def matchingKind (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«entityKind».name with
  | .error _ => true
  | .ok (.str "company") => true
  | _ => false

def matchingDate (j : Json) (date : String) : Bool :=
  match j.getObjVal? TaxKernel.K.«date».name with
  | .error _ => true
  | .ok (.str d) => d == date
  | _ => false

def foreignPlace (s : String) : Bool :=
  s.length == 2 && s.all (fun c => 'A' <= c && c <= 'Z') && s != "CN"

def facts : List String :=
  ["residentEnterpriseVerified", "sameEnterpriseForeignBranchVerified",
   "fullCalendarYearAggregationVerified", "oneCompletedDirectShareSaleVerified",
   "ordinaryForeignSourceEquityVerified", "finalFiscalLossAndBasisVerified",
   "annualBranchNetLossEqualsShareLossVerified", "noOtherForeignBranchesOrIncomeVerified",
   "lossAlreadyInCombinedProfitVerified", "noPriorLossAdjustmentVerified",
   "domesticProfitVerified", "finalRMBAmountsVerified",
   "existingDomesticLossesForwardVerified", "ordinaryRateStatusVerified",
   "noSpecialExemptionConsolidationOrCreditVerified"]

def addLoss (g : CanonGlobal) (amount : Int) : CanonGlobal :=
  if amount == 0 then g else
  let addBacks := g.company.addBacks + amount
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«addBacks».name (toJson addBacks)
  { g with company := { g.company with addBacks }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def loss (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let t := co.getObjValD TaxKernel.K.«foreignBranchShareLoss».name
  let y := (integer g.raw "year" none).getD 0
  let amount := (integer t "annualNetLoss" none).getD 0
  let domestic := (integer t "domesticProfitBeforeCombinedLoss" none).getD 0
  let place := TaxKernel.K.«branchCountry».str t
  let date := TaxKernel.K.«saleDate».str t
  if g.entity != .company || !g.companyOnly || !matchingKind g.raw ||
      (y != 2025 && y != 2026) || y != g.year || integer t "taxYear" none != some y ||
      TaxKernel.K.«annualFrom».str t != toString y ++ "-01-01" ||
      TaxKernel.K.«annualTo».str t != toString y ++ "-12-31" ||
      date != toString y ++ "-06-30" || !validDate date || !matchingDate g.raw date ||
      !foreignPlace place || TaxKernel.K.«issuerCountry».str t != place ||
      TaxKernel.K.«branchLegalType».str t != "sameEnterpriseBranch" ||
      TaxKernel.K.«instrument».str t != "ordinaryCompanyShare" ||
      amount <= 0 || domestic <= 0 ||
      integer co "shareGain" none != some (-amount) ||
      integer co "profit" none != some (domestic - amount) ||
      integer co "profit" none != some g.company.profit ||
      integer co "addBacks" != some g.company.addBacks ||
      integer co "exemptIncome" != some g.company.exemptIncome ||
      g.company.addBacks < 0 || g.company.exemptIncome < 0 ||
      domestic - g.company.exemptIncome <= 0 ||
      integer co "lossesForward" != some g.company.lossesForward || g.company.lossesForward < 0 ||
      CnGlobal.Qualification.hasHigh g || CnGlobal.Qualification.hasSmall g ||
      CnGlobal.Corporate.factualRate g != 2500 ||
      CnGlobal.Corporate.factualRate (addLoss g amount) != 2500 ||
      !g.assets.isEmpty || !g.disposals.isEmpty || !g.incomes.isEmpty ||
      !emptyField g.raw "assets" || !emptyField g.raw "disposals" || !emptyField g.raw "incomes" ||
      !facts.all (verified t)
  then 0 else amount

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      (f.run args (addLoss g (loss g)) previous).map fun c =>
        if loss g > 0 && c.oecd == .cit && c.isId CnGlobal.ChargeIds.enterpriseIncomeTax then
          { c with statute := c.statute ++
              "; 企业所得税法2018 arts3,5,17,53,56/实施条例2024 art7(3): verified annual same-enterprise foreign-branch share loss cannot reduce domestic branch profit; both2025/2026" }
        else c }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with families := m.families.map wrapFamily,
           unsupported := fun args g => m.unsupported args g ++
             (if loss g > 0 then
                ["CN foreign-branch share loss: verified final annual foreign-branch net loss already in combined profit is added back under EIT Law art17; domestic profits remain taxed at the existing ordinary rate. Complete same-enterprise/source/year/fiscal-CNY/recognition/accounting facts are supplied. Other foreign profits or branches, subsidiaries, source allocation, basis or currency calculations, special regimes, and foreign loss carryforward require separate treatment."]
              else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CnGlobal.ForeignBranchShareLoss
