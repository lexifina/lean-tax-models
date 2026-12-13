import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import AmerCommon.Basic

/-!
Ecuador,national income tax,2025/2026. Original official Gazette3S587,
29November2021, Law economic/sustainability Article45: "Las utilidades que
perciban las sociedades domiciliadas o no en el Ecuador"; "de sociedades
domiciliadas o establecimientos permanentes en Ecuador"; "impuesto a la
renta único con tarifa del 10%". Original PDF50/51 read. No minimum stake
or holding condition in that provision. A restructuring with identical
beneficial owners/proportions is a non-event; excluded here. Listed venue
relief in LRTI9(24)/Law2021art31(5) is a separate conditional rule, also
excluded. No universal company-share exemption follows.

Original Law2014art14/GazetteSupp405,29December2014: "El ingreso gravable
corresponderá al valor real de la enajenación"; "valor nominal, el valor de
adquisición, o el valor patrimonial proporcional"; "gastos directamente
relacionados con la enajenación". Final legally applicable valuation is a
verified input, never computed from historical cost as a general rule.
The2025-10-28valuation amendment/currentER and its original numbered text
are not fully certified; only a final externally verified fiscal result
matching this single sale's declared result is accepted. Entire ordinary
company fiscal accounting/status must be verified; special regimes,
losses, credit/treaty/nonresident/indirect/PE-source and listed relief
cases are outside. Actual profit is preserved; only the existing ordinary
company charge is recomputed before adding the distinct unique tax.
Full original words, URLs, versions, hashes, annual reasoning and condition
status: cover/SG1/EC_share_income_20261127/evidence.json.
-/
namespace EcGlobal.ShareIncome
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["ecShareResidentSocietyVerified", "ecShareDirectLegalShareVerified",
   "ecShareEcuadorDomiciledIssuerVerified", "ecShareActualNonRestructuringSaleVerified",
   "ecShareOutsideExchangeReliefVerified", "ecShareFinalFiscalGainVerified",
   "ecShareGainAlreadyInProfitVerified", "ecShareCompleteOrdinaryAccountsVerified"]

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
  let amount := (nonnegativeWhole co "ecShareFinalFiscalGain" none).getD (-1)
  let ordinary := (nonnegativeWhole co "ecShareOrdinaryTaxableProfit" none).getD (-1)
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
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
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
    c.isId AmerCommon.corpCitId  -- L057 (reviewer D11): by the id corpFamily sets (was: event "year" and the tax text)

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
        let replacement := { replacement with statute := "LRTI art37 ordinary company income; Law economic/sustainability2021 art45 (RO3S587,29Nov2021) distinct unique tax on verified direct Ecuador-share sale; LRTI basis inserted by Law incentives/production2014 art14 (ROSupp405,29Dec2014); final applicable fiscal valuation supplied, not computed;2025/2026" }
        original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def finalTaxFamily (m : GlobalModel) : Family :=
  { name := "1200 impuesto a la renta unico sobre utilidad en acciones",
    covers := [.cit],
    run := fun args g _ =>
      if qualified m args g then
        let amount := gain g
        [charge .cit "Impuesto a la renta unico sobre utilidad en acciones (10 %)"
          amount (fun _ => amount) (fun n => divR .down (1000 * n) BP)
          (bearer := .entity) (event := "share sale")
          (statute := "Law economic/sustainability2021 art45: sociedades domiciliadas o no en Ecuador; de sociedades domiciliadas o establecimientos permanentes en Ecuador; impuesto a la renta unico con tarifa del 10%; actual verified direct non-exchange sale by resident company; final fiscal gain supplied under LRTI basis/Law2014art14;2025/2026")]
      else [] }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year ||
      !facts.any (fun k => boolField (g.raw.getObjValD TaxKernel.K.«company».name) k false) then [] else
  if qualified m args g then
    ["Verified resident-company actual direct Ecuador-share sale: Law2021art45 applies the separate10% income tax to final fiscal gain. That gain is excluded from the compatible ordinary company charge; actual profit/resources and other charges remain. Final valuation and transaction/source classification supplied; exchange relief, indirect sales, restructurings, treaties, losses and special regimes need separate treatment."]
  else
    ["1200 uncomputed: separate share-income treatment requires all verified resident-society, direct Ecuador-domiciled legal-share, actual non-restructuring sale, outside-exchange-relief, final fiscal-gain, gain-already-in-profit and complete ordinary-accounting facts, one matching positive unlisted sale and a compatible ordinary company assessment. Stake/holding alone do not establish source or exemption; loss, mixed, valuation-adjusted and special profiles need separate treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f) ++ [finalTaxFamily m]
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end EcGlobal.ShareIncome
