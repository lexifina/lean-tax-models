import CnGlobal.MF
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnGlobal.FamilyIds

/-!
China, national, NEEQ share transfers. 财税〔2018〕137号I:
「自2018年11月1日（含）起」「挂牌后取得的股票」「暂免征收个人所得税」.
II: original shares「挂牌前取得的股票」,「适用20%的比例税率」.
This narrow cash-lot subset excludes descendants, gifts and special histories.
IITLaw2018 arts3(3),6(1)(5):「百分之二十」,
「收入额减除财产原值和合理费用后的余额」. The approved fiscal net amount
is supplied; its legal basis is not inferred from the historical purchase price.
Announcement2024No14 and its official scope explanationIII include137/NEEQ
original shares in the continuing transfer framework. Both2025/2026 income
years; no indexed amount. The current NPC law and full official source URLs,
version dates, hashes, operative paragraphs and every condition are recorded in
cover/SG1/CN_share_admin_sources_20261127_232649/SOURCE_CONDITIONS.md.
One resident natural person, one full positive cash lot, NEEQonly, complete
ordinary ownership/fiscal facts, no duplicate income, credit, relief, treaty,
departure or other context. Original taxable amounts must be exact wholeCNY;
fractional tax, losses, collection and withholding are outside this subset.
Unsupported/conflicting records preserve all original output. No generic
listed-share exemption or corporate participation rule is changed.
-/
namespace CnGlobal.NeeqShareOrigin
open Lean TaxKernel TaxKernel.Global

def integer (j : Json) (key : String) (missing : Option Int := none) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int)^n.exponent
    if n.mantissa % den == 0 then some (n.mantissa/den) else none
  | _ => none

def absent (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with | .error _ => true | _ => false

def verified (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with | .ok (.bool true) => true | _ => false

def knownKeys (j : Json) (keys : List String) : Bool :=
  match j.getObj? with | .ok obj => obj.toList.all (fun (k, _) => keys.contains k) | _ => false

def required : List String :=
  ["naturalPersonAndCNResidenceVerified", "neeqMarketAndDomesticIssuerVerified",
   "ordinaryCashAcquisitionAndSaleVerified", "completeSingleLotOwnershipHistoryVerified",
   "noDescendantOrSpecialShareHistoryVerified", "continuousNeeqAndNoOtherExchangeVerified",
   "actualProceedsVerified", "approvedFiscalBasisVerified", "completeReasonableCostsVerified",
   "finalOrdinaryLiabilityVerified", "noPriorPITOrWithholdingCreditVerified",
   "noOtherIncomeReliefOrTreatyVerified", "sourceClassification137Verified",
   "noDepartureOrPartialYearVerified", "noShareAmountsInOtherInputsVerified"]

def profile (g : CanonGlobal) : Option (Int × Int × String) := do
  let e := g.raw.getObjValD TaxKernel.K.«cnNeeqShareOrigin».name
  let h := g.raw.getObjValD TaxKernel.K.«household».name
  let adults := TaxKernel.K.«adults».arr h
  let a := adults.getD 0 Json.null
  let year ← integer g.raw "year"
  let d ← match g.disposals with | [d] => some d | _ => none
  let js := TaxKernel.K.«disposals».arr g.raw
  let j := js.getD 0 Json.null
  let origin := TaxKernel.K.«origin».str e
  let kind := TaxKernel.K.«kind».str j
  let acq := TaxKernel.K.«acquisitionDate».str e
  let listing := TaxKernel.K.«firstNeeqListingDate».str e
  let sold := TaxKernel.K.«date».str j
  let q ← integer e "acquiredShares"
  let rate : Int := if origin == "preListingCashLot" then 20 else 0
  if g.entity != .household || (year != 2025 && year != 2026) || (g.year : Int) != year ||
      !knownKeys g.raw ["id","country","year","kind","entity","schema","date","household","disposals","cnNeeqShareOrigin"] ||
      !knownKeys h ["id","country","year","date","adults","capitalGains","dividends","interest","charitable"] ||
      !knownKeys a ["age","wages","resident","year","date"] ||
      !knownKeys j ["kind","listed","person","date","proceeds","cost","costs","indexBp"] ||
      !knownKeys e (["origin","instrumentClass","taxYear","person","market","currency","acquisitionDate",
        "firstNeeqListingDate","acquiredShares","disposedShares","fiscalGain","fiscalBasis","proceeds","costs"] ++ required) ||
      !(required.all (verified e)) || TaxKernel.K.«market».str e != "NEEQ" || TaxKernel.K.«currency».str e != "CNY" ||
      integer e "taxYear" != some year || integer e "person" != some 0 ||
      !["preListingCashLot","postListingMarketCashLot"].contains origin ||
      !["listedShares","unlistedShares"].contains kind || TaxKernel.K.«instrumentClass».str e != kind ||
      d.kind != (if kind == "listedShares" then .listedShares else .unlistedShares) ||
      !(match j.getObjVal? TaxKernel.K.«listed».name with | .ok (.bool b) => b == (kind == "listedShares") | _ => false) ||
      d.listed != (kind == "listedShares") || js.size != 1 ||
      integer j "person" != some 0 || d.person != 0 || q <= 0 || integer e "disposedShares" != some q ||
      !validDate acq || !validDate listing || !validDate sold || (sold.take 4).toString != toString year ||
      listing >= sold || (if rate == 20 then acq >= listing else acq <= listing || acq >= sold) ||
      integer j "proceeds" != some d.proceeds || integer j "cost" != some d.cost ||
      integer j "costs" (some 0) != some d.costs ||
      integer e "proceeds" != some d.proceeds || integer e "fiscalBasis" != some d.cost ||
      integer e "costs" != some d.costs || integer e "fiscalGain" != some d.gain ||
      d.proceeds < 0 || d.cost < 0 || d.costs < 0 || d.gain <= 0 || (d.gain*rate)%100 != 0 ||
      integer j "indexBp" (some 10000) != some 10000 || d.indexBp != 10000 ||
      adults.size != 1 || g.household.adults.length != 1 || !verified a "resident" ||
      !(["capitalGains","dividends","interest","charitable"].all fun k => integer h k (some 0) == some 0) ||
      !([g.raw,h,a].all fun x => integer x "year" (some year) == some year &&
        (absent x "date" || TaxKernel.K.«date».str x == s!"{year}-12-31")) ||
      !g.incomes.isEmpty || g.household.capitalGains != 0
  then none else some (d.gain,rate,origin)

def explanation : String :=
  "CN NEEQ share origin: one verified resident natural person, one complete ordinary cash lot sold in full, continuous NEEQ-only status, corroborated first-listing/acquisition dates and approved fiscal proceeds/basis/costs. Pre-listing original shares receive exact20%net-income tax; post-listing ordinary market-acquired nonoriginal shares receive the137I exemption. Other ownership/basis histories, losses, fractional-CNYtax, relief, credits, other exchanges, departure and collection remain outside this scope."

def citation (origin : String) : String :=
  if origin == "preListingCashLot" then
    "个人所得税法2018 arts3(3),6(1)(5); 财税〔2018〕137号II; 公告2024第14号: verified original NEEQ cash lot, ordinary20%finalnetincome,2025/2026; collection not computed"
  else
    "财税〔2018〕137号I: verified ordinary market-acquired nonoriginal NEEQ cash lot after firstlisting,temporary full income exemption from2018-11-01,2025/2026"

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map fun f =>
      if f.id != some CnGlobal.FamilyIds.fam1100CapitalGains then f else
      { f with run := fun args g previous =>
          match profile g with
          | none => f.run args g previous
          | some (gain,rate,origin) =>
              (f.run args g previous).filter (fun c => !(c.oecd == .pit && c.disposal == some 0)) ++
              [charge .pit "个人所得税（新三板股票转让）" gain (if rate == 0 then fun _ => 0 else id)
                (fun base => base*rate/100) (event := "disposal 1") (disposal := some 0) (level := .central) (statute := citation origin)] }
    unsupported := fun args g => m.unsupported args g ++
      (if (profile g).isSome then [explanation] else []) }

def dated (args : List String) (d : DatedModel) : DatedModel :=
  if args != ["--global"] then d else
  { d with base := wrap d.base, years := d.years.map wrap }

end CnGlobal.NeeqShareOrigin
