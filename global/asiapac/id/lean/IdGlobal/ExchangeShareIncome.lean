import IdGlobal.MF
import IdGlobal.NonresidentShareIncome
import TaxKernel.Keys
import TaxKernel.KeyRead
import IdGlobal.FamilyIds
import IdGlobal.ChargeIds

/-!
Indonesia, national income tax,2025/2026. PMK81/2024 art244:
"orang pribadi atau Badan ... bersifat final sebesar 0,1 % (nol koma satu
persen) dari jumlah bruto nilai transaksi penjualan saham". Rate0.1%=10bp.
Art245(1): exchange/broker withholding at settlement. Art484:
"mulai berlaku pada tanggal 1 Januari 2025". The same gross-proceeds rule
for individuals/bodies is independently in PP41/1994 art1(1), as amended
by PP14/1997 artI(1). No gain or holding threshold is introduced here.
PMK81arts246–249 preserve founder-origin/history/additional-tax rules;
this branch requires verified non-founder history. PMK11/25 art20,
PMK53/25 artI, PMK54/25 artI and PMK1/26 artI leave244–249 and their
section intact. URLs, original words, versions, hashes, annual selection,
conditions and recorded source-footer discrepancy: cover/SG1/ID_exchange_20261127/evidence.json.

Only one verified actual domestic-exchange sale by an ordinary resident
company, complete fiscal proceeds/basis/expenses and ordinary final liability,
with the transaction already separated in the canonical fiscal accounts.
Profit is the actual accounting profit INCLUDING the sale result; its gain
is already in exemptIncome or its loss in addBacks. Those inputs must match
the verified ordinary fiscal profit. This helper does not create exclusions
or loss deductions; it adds the missing final corporate income-tax charge.
Founders, foreign/treaty or special regimes, mixed sales, incomplete fiscal
separation and prior final charges remain outside this branch.
-/
namespace IdGlobal.ExchangeShareIncome
open Lean TaxKernel TaxKernel.Global

def facts : List String :=
  ["idExchangeShareResidentCompanyVerified", "idExchangeShareActualDomesticExchangeSaleVerified",
   "idExchangeShareNonFounderHistoryVerified", "idExchangeShareGrossProceedsVerified",
   "idExchangeShareFiscalBasisAndExpensesVerified", "idExchangeShareFinalLiabilityVerified",
   "idExchangeShareOrdinaryIncomeSeparationVerified", "idExchangeShareNoPriorFinalTaxChargeVerified",
   "idExchangeShareCompleteSingleSaleVerified"]

def proceeds (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let price := TaxKernel.K.«idExchangeShareFiscalProceeds».int co (-1)
  let ordinary := TaxKernel.K.«idExchangeShareOrdinaryFiscalProfit».int co (-1)
  if ![2025, 2026].contains g.year || g.entity != .company ||
      !facts.all (fun k => boolField co k false) || price <= 0 || ordinary < 0 ||
      !g.incomes.isEmpty || (TaxKernel.K.«incomes».arr g.raw).size != 0 ||
      g.company.lossesForward != 0 ||
      g.company.dividendsReceived != 0 then 0 else
  match g.disposals with
  | [d] =>
    if d.kind == .listedShares && d.listed && d.person == 0 &&
        d.proceeds == price && d.cost >= 0 && d.costs >= 0 && d.indexBp == 10000 &&
        g.company.profit - d.gain == ordinary &&
        g.company.exemptIncome == max 0 d.gain &&
        g.company.addBacks == max 0 (-d.gain) then price else 0
  | _ => 0

def family : Family :=
  { name := "1200 verified exchange share-sale income"
    covers := []
    run := fun _ g previous =>
      let price := proceeds g
      if price == 0 || previous.any (fun c => c.oecd == .cit && c.disposal == some 0) then [] else
      [charge .cit "PPh final transaksi penjualan saham di bursa" price id
        (fun x => divR .down (10 * x) BP)
        (event := "disposal 1") (disposal := some 0) (level := .central)
        (statute := "PMK81/2024 art244,245(1),484; PP41/1994 art1(1),PP14/1997 artI(1); verified resident company, actual domestic-exchange non-founder sale,0.1%gross proceeds, ordinary fiscal income already separated;2025/2026")] }

def diagnostics (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year ||
      !facts.any (fun k => boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false) then [] else
  ["Exchange share-sale income: only a complete verified actual domestic-exchange non-founder sale by an ordinary resident company with fiscal proceeds/basis/expenses, ordinary final liability, no prior final charge and matching canonical fiscal separation receives this assessment. The final charge uses gross proceeds, including a sale at a loss. Founders, foreign/treaty/special cases, mixed records, unverified exchange facts and incomplete fiscal accounts require separate treatment; ordinary company income and other charges are preserved."]

/-- A qualified company sale receives one final assessment. The general share
family can also emit a PIT-coded charge for a company; replace that charge
within this verified scope before adding the corporate assessment. PP41/1994
art1(1), PP14/1997 artI(1), PMK81/2024 art244 impose one 0.1% gross tax. -/
def wrapExistingFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      let charges := f.run args g previous
      let price := proceeds g
      if price == 0 || f.id != some IdGlobal.FamilyIds.fam1100PphFinalPenjualanSahamDiBursa01 then charges else
        charges.filter (fun c => !(c.oecd == .pit && c.disposal == some 0 &&
          c.isId IdGlobal.ChargeIds.PPhFinalPenjualanSahamDiBursa01 && c.base == price)) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapExistingFamily ++ [family]
    unsupported := fun args g => m.unsupported args g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := IdGlobal.NonresidentShareIncome.wrap (wrap d.base), years := d.years.map (fun m => IdGlobal.NonresidentShareIncome.wrap (wrap m)) }
end IdGlobal.ExchangeShareIncome
