import CnGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
China, national: IITLaw2018 art.3(3), "财产转让所得 ... 税率为百分之二十";
art.6(1)(5), "收入额减除财产原值和合理费用后的余额". Rate20%=2000bp.
财税〔2010〕70号 I(2): "个人从机构或其他个人受让的未解禁限售股";
II(1): "通过证券交易所集中交易系统或大宗交易系统转让限售股";
III(2): actual exchange transfer price; III(4): tax-authority-approved basis.
国税发〔2010〕8号 I(1)(2): "按照实际转让收入与实际成本" and matching
actual proceeds/original cost. The ordinary market-acquired listed-share
exemption is distinct (III(2)). 公告2024年第14号, effective27December2024,
continues restricted-share income taxation and changes collection location.
Current official IIT metadata selects2018 law effective1January2019 for both
2025/2026. Original URLs, versions, hashes, full words and conditions:
cover/SG1/CN_restricted_income_20261127/evidence.json.

Narrow scope: one resident natural person, one SSE/SZSE listed-share sale
through the central exchange system, shares received from an institution or
another person while unreleased under70I(2), actual sale proceeds, approved
fiscal basis, complete deductible costs, final ordinary liability and no
previous income-tax inclusion. It applies20% only to the matching positive
fiscal net gain. Prepayments/refunds, deemed basis, other restricted origins outside the separately verified167II(1)/(2) branch,
other exchanges, noncash transfers, losses and special relief remain separate.
Existing securities transaction tax and all other charges are preserved.
-/
namespace CnGlobal.RestrictedShareIncome
open Lean TaxKernel TaxKernel.Global

def facts : List String :=
  ["cnRestrictedShareNaturalPersonVerified", "cnRestrictedShareAcquiredUnreleased70I2",
   "cnRestrictedShareExchangeSale70II1", "cnRestrictedShareActualProceedsVerified",
   "cnRestrictedShareApprovedBasis70III4", "cnRestrictedShareCompleteCostsVerified",
   "cnRestrictedShareFinalLiabilityVerified", "cnRestrictedShareNotAlreadyInPIT",
   "cnRestrictedShareNoPrepaymentCreditVerified"]

/- Original-holder scope: 财税2009第167号 II(1)/(2), "原非流通股股份" /
"首次公开发行股票并上市的公司形成的限售股"; VI, "转让股票视同为先转让限售股".
III, "每次限售股转让收入，减除股票原值和合理税费后的余额"; I,
"适用20%的比例税率". 财税2011第108号 II/III requires applicable accepted
quantity-weighted actual cost. 公告2026第26号 I/III retains20%actual final
liability; collection/deemed cost/post-release bonus origins are separate.
Original source/version/year/hash/all conditions: cover/SG1/
CN_personal_regulation_20261128_103102/SOURCE_CONDITIONS.md. Both actual years
use this authored outer dated wrapper; no generated module is edited. -/
def originalDeclarations : List String :=
  ["cnRestrictedShareOriginal167II1orII2Verified",
   "cnRestrictedShareOriginalActualBasisVerified",
   "cnRestrictedShareMixedPositionAllocationVerified"]

def originalFacts : List String :=
  facts.filter (fun k => k != "cnRestrictedShareAcquiredUnreleased70I2" &&
    k != "cnRestrictedShareApprovedBasis70III4") ++ originalDeclarations

def taxableGain (g : CanonGlobal) : Int :=
  let c := g.household
  let amount := TaxKernel.K.«cnRestrictedShareFiscalGain».int c.raw (-1)
  let exchange := TaxKernel.K.«cnRestrictedShareExchange».str c.raw
  if ![2025, 2026].contains g.year || g.entity != .household ||
      c.adults.length != 1 ||
      !(facts.all (fun k => boolField c.raw k false) ||
        originalFacts.all (fun k => boolField c.raw k false)) ||
      !["SSE", "SZSE"].contains exchange || amount <= 0 ||
      c.capitalGains != 0 || !g.incomes.isEmpty then 0 else
  match g.disposals with
  | [d] =>
    if d.kind == .listedShares && d.listed && d.person == 0 &&
        d.proceeds >= 0 && d.cost >= 0 && d.costs >= 0 && d.indexBp == 10000 &&
        amount == d.gain then amount else 0
  | _ => 0

def family : Family :=
  { name := "1100 verified restricted-share income"
    covers := []
    run := fun _ g previous =>
      let gain := taxableGain g
      if gain == 0 || previous.any (fun c => c.oecd == .pit && c.disposal == some 0) then [] else
      [charge .pit "个人所得税 (限售股转让所得)" gain id
        (fun x => divR .down (2000 * x) BP)
        (event := "disposal 1") (disposal := some 0) (level := .central)
        (statute := if facts.all (fun k => boolField g.household.raw k false) then
          "个人所得税法2018 art3(3),6(1)(5); 财税2010第70号 I(2),II(1),III(2),III(4); 国税发2010第8号 I(1)(2); 公告2024第14号: verified acquired-unreleased SSE/SZSE share, actual net fiscal exchange-sale gain, ordinary20%,2025/2026; prepayments/credits not computed"
        else "财税2009第167号 I,II(1)(2),III,VI; 财税2011第108号 II,III; 个人所得税法实施条例2018 art16,17; 财税2010第70号 II(1); 公告2024第14号; 公告2026第26号 I,III (2026 only): verified original-holder restricted-share scope, actual accepted fiscal basis, restricted-first allocation, ordinary20%final net gain,2025/2026; deemed cost/prepayments/credits not computed")] }

def diagnostics (g : CanonGlobal) : List String :=
  if originalDeclarations.any (fun k => boolField g.household.raw k false) then
    ["Original-holder restricted-share income requires complete verified167II(1)/(2) history, accepted actual fiscal basis including applicable weighted lots/adjustments, restricted-first allocation, resident single person, SSE/SZSE central sale, matching positive unindexed fiscal gain, final ordinary liability, no existing PIT inclusion and no prepaid credit. Other origins, noncash, unallocated mixed positions, deemed basis, collection and losses require separate treatment."]
  else if !facts.any (fun k => boolField g.household.raw k false) then [] else
  ["Restricted-share income: only complete verified70I(2) acquired-unreleased shares of a single resident natural person, sold through SSE/SZSE central trading with actual proceeds/approved basis/deductible costs and final ordinary liability, receives this net-gain assessment. Other origins, exchanges, transfers, deemed basis, prepayments, losses and incomplete facts require separate treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CnGlobal.RestrictedShareIncome
