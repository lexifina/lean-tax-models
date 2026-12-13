import IdGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Indonesia, national income tax,2025/2026. PMK81/2024 art1(149):
"Perseroan adalah perseroan terbatas dalam negeri ... tidak berstatus sebagai
emiten atau perusahaan publik". Art238(1),(3),(4): nonresident seller without
a permanent establishment,20% of estimated net income; estimated net is25%
of sale price, hence final5% of price. Art238(2) requires Indonesia's actual
treaty taxing right. Art239 specifies purchaser withholding or issuer
collection when the purchaser is also nonresident. Art484 starts1January2025.
The previously read PMK11/2025 art20, PMK53/2025 artI, PMK54/2025 artI and
PMK1/2026 artI leave1(149)/238–240 and their section unchanged.
Official URLs, original hashes/words, annual scope and every condition:
cover/SG1/ID_2026_income_20261128_040922/PMK81_DIRECT_SHARE_SELECTED.json
and PMK81_NEW_TARGET_ANNUAL_SCOPE.json. Ordinary annual gain/loss law and
PP55/2022 art39 indirect transactions remain separate.

Only a complete verified direct sale of actual shares in that domestic
nonpublic issuer, by a nonresident company without a PE, with current final
liability and actual treaty taxing right, receives this assessment. Accounts
already include the sole nominal sale result and have its final-income fiscal
separation; ordinary fiscal income is zero. This helper creates no gain
exclusion, loss deduction or ordinary-tax switch. A positive sale price is
taxed also when the sale produces a loss. Integral levies only: price must be
divisible by20; other precision cases retain their existing output. The
payer/issuer collection procedure and filing are not computed here.
-/
namespace IdGlobal.NonresidentShareIncome
open Lean TaxKernel TaxKernel.Global

def facts : List String :=
  ["idNonresidentShareSellerCompanyVerified", "idNonresidentShareSellerNoPeVerified",
   "idNonresidentShareIssuer149Verified", "idNonresidentShareDirectOwnershipVerified",
   "idNonresidentShareActualDomesticSaleVerified", "idNonresidentShareFiscalPriceAndBasisVerified",
   "idNonresidentShareCurrentFinalLiabilityVerified", "idNonresidentShareTreatyTaxingRightVerified",
   "idNonresidentShareOrdinaryIncomeSeparationVerified", "idNonresidentShareNoOtherIndonesiaIncomeVerified",
   "idNonresidentShareNoPriorFinalTaxChargeVerified", "idNonresidentShareCompleteSingleSaleVerified"]

def proceeds (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let price := TaxKernel.K.«idNonresidentShareFiscalPrice».int co (-1)
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || price <= 0 || price % 20 != 0 ||
      !g.incomes.isEmpty || (TaxKernel.K.«incomes».arr g.raw).size != 0 ||
      (TaxKernel.K.«disposals».arr g.raw).size != 1 ||
      !g.transfers.isEmpty || !g.purchases.isEmpty || !g.consumption.isEmpty ||
      !g.company.sales.isEmpty || !g.company.inputs.isEmpty ||
      !g.company.paymentsAbroad.isEmpty || !g.company.flags.isEmpty ||
      g.company.turnover != 0 || g.company.lossesForward != 0 ||
      g.company.dividendsReceived != 0 || g.company.dividendsPaid != 0 ||
      g.company.interestExpense != 0 || g.company.payroll != 0 then 0 else
  match g.disposals with
  | [d] =>
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        d.proceeds == price && d.cost >= 0 && d.costs >= 0 && d.indexBp == 10000 &&
        g.company.profit == d.gain && g.company.exemptIncome == max 0 d.gain &&
        g.company.addBacks == max 0 (-d.gain) then price else 0
  | _ => 0

def family : Family :=
  { name := "1200 verified nonresident share-sale income"
    covers := []
    run := fun _ g previous =>
      let price := proceeds g
      if price == 0 || previous.any (fun c => c.disposal == some 0 &&
          (c.oecd == .cit || c.oecd == .pit)) then [] else
      [charge .cit "PPh final penjualan saham oleh badan luar negeri" price id
        (fun b => b / 20) (event := "disposal 1") (disposal := some 0) (level := .central)
        (statute := "PMK81/2024 art1(149),238(1)–(4),239,484; verified actual direct sale of domestic nonpublic PT shares by nonresident company without PE; actual treaty taxing right; final20%of25%ofsaleprice=5%gross; pre-existing final-income fiscal separation;2025/2026")] }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    unsupported := fun args g =>
      let old := m.unsupported args g
      if proceeds g == 0 then old else
      old.filter (fun s => s != "typed unlisted share gain: ordinary Pasal 17 treatment not modelled") ++
      ["PMK81 art238: this complete verified nonresident-company direct sale of domestic nonpublic PT shares has final5%gross-price income tax, including a sale at a loss. Other seller, issuer, treaty, indirect-sale, mixed-account and precision cases require their own facts and treatment."] }
end IdGlobal.NonresidentShareIncome
