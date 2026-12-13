import TaxKernel.Global2
import BrGlobal.Corporate
import BrGlobal.Transfers
import BrGlobal.Pit
import BrGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import BrGlobal.FamilyIds
import BrGlobal.ChargeIds

/-!
# Brazil: optional inputs read by the 2025 model and the 2026 key (absent by default)

Every family and wrapper here books nothing and changes nothing unless the line carries one of the keys below; a line
without them gives the same output as before (evidence: `cover/WA/compat/BR.txt`).

| Key (record) | Provision |
|---|---|
| `company.icmsSales`, `icmsState`, `icmsCredits`, `icmsInternalBp`, `icmsPresumedCreditBp`, `icmsBenefitItem`, `remitsTax` | ICMS on the company's own operations: LC 87/1996 arts. 12, 13 § 1 I, 19-20, 24-25; CF art. 155 § 2 IV, VII-VIII, X a; Resoluções do Senado 22/1989 and 13/2012; Lei SP 6.374/1989 art. 34 I; LC 160/2017 art. 3 § 2 (as amended by LC 186/2021) and Convênio ICMS 190/2017 |
| `household.adults[].profitSharing`, `profitSharingPayments`, `profitSharingAgreement`, `profitSharingMonth`, `profitSharingInstallments` | Lei 10.101/2000 arts. 2, 3 §§ 2, 5 (exclusive table); Lei 8.212/1991 art. 28 § 9 j |
| `transfers[].donorState`, `pensionPlan`, `bookValue` | ITCMD (São Paulo), Lei SP 10.705/2000 arts. 6, 9, 13, 14 § 3, 16; STF Tema 1214 |
| `purchases[].contributionInKind`, `capitalCredited`, `acquirerRealEstateActivity` | CF art. 156 § 2 I; CTN art. 37; STF Tema 796 |
| `entity.regime` "lucroPresumido" or `company.flags` "lucroPresumido", `presumidoActivity`, `presumidoOtherIncome`, `priorYearRevenue` | Lei 9.249/1995 arts. 15, 20; Lei 9.430/1996 art. 25; Lei 9.718/1998 arts. 2, 3, 13; LC 224/2025 art. 4 §§ 4-5 (2026) |
| `company.mergerGoodwill` {amount, months, relatedParties, appraisalFiled} | Lei 12.973/2014 arts. 20, 22, 25 |
| `incomes[]` kind "controlledEntityProfit" / "fundIncome" (`lowTaxJurisdiction`, `activeIncomeBp`, `distributed`, `fundType`, `shortTerm`) | Lei 14.754/2023 arts. 2, 3, 5, 17, 18, 23-24; Lei 11.033/2004 art. 3 |
| `documents[]` kind "insurancePolicy", class "rural" | Decreto 6.306/2007 art. 23 III (insurance operation exempt from IOF) |
| `incomes[]` kind "interest", class "brSavingsDeposit", payer "bank"; or single-source `incomePayers.interest` with the same facts | Lei 8.981/1995 art. 68 III (income of an individual from a qualifying savings deposit account exempt) |
| `incomes[]` kind "interest", class "brDER" or "brMortgageLetter"; or single-source `incomePayers.interest` with the same class | Lei 8.981/1995 art. 68 III (individual income from qualified special remunerated deposits and mortgage letters exempt) |
| `company.art22Para1Institution`, `socialContributionRegime="ordinary"`, `art22Para1TaxableBaseConfirmed`, employee `payroll` and/or `insuredIndividualServiceRemuneration` | Lei 8.212/1991 art. 22 § 1 (additional 2.5 % for listed institution classes on bases I and III) |
| `stockTradingMonths[]` with BR exchange, month, class, net gain, complete month/loss facts and share-sales total | Lei 11.033/2004 arts. 2 I-II, 3 I (day trade 20 %, other gains 15 %, spot-share monthly-sales exemption up to R$ 20,000) |
| `brDividendPayerMonths[]` with one complete 2026 payer/recipient/month series of dated, post-2025-result payments | Lei 9.250/1995 art. 6º-A (Lei 15.270/2025): withholding above R$ 50,000 in one payer-month at 10 % of the whole sum, with art. 6º-A § 3º I-III historical-profit exception |
| `brIrpfmAnnual` with complete 2026 annual income, § 1º/§ 7º exclusions, § 3º credits, optional art. 16-B payer financial-statement reducer, and art. 6º-A advance withholding credit/refund | Lei 9.250/1995 arts. 13, 16-A and 16-B (Lei 15.270/2025): annual minimum tax IRPFM above R$ 600,000 (linear to 10 % at R$ 1,200,000), art. 16-B reducer conditioned on § 4º financial statements or § 6º simplified non-lucro-real records, and refundable art. 6º-A credit under § 5º-§ 6º |
-/

namespace BrGlobal.Cover
open TaxKernel TaxKernel.Global AmerCommon BrGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def adultsJ (g : CanonGlobal) : List Json := arr ((g.raw.getObjValD TaxKernel.K.«household».name).getObjValD TaxKernel.K.«adults».name)
def bp (x r : Int) : Int := divR .down (x * r) BP
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-! ## ICMS on a company's own operations -/

/-- Resolução do Senado 22/1989 art. 1 § único: 7 % on operations from the South and Southeast (Espírito Santo
excepted) to the North, Northeast, Centre-West and Espírito Santo; 12 % otherwise (art. 1 caput); Resolução do Senado
13/2012 art. 1: 4 % on imported goods (import content above 40 %). -/
def southSE : List String := ["SP", "RJ", "MG", "PR", "SC", "RS"]
def interstateBp (orig dest : String) (imported : Bool) : Int :=
  if imported then 400 else if southSE.contains orig && !southSE.contains dest then 700 else 1200

/-- Internal rate of a State: São Paulo 18 % (Lei SP 6.374/1989 art. 34 I); another State's rate is the line's
`icmsInternalBp` (its own law; −1 when not given). -/
def internalBp (state : String) (dflt : Int) : Int := if state == "SP" then 1800 else dflt

/-- LC 160/2017 art. 3 § 2 (LC 186/2021): benefits reinstated under Convênio ICMS 190/2017 last to 31 December 2032
for items I-IV (industry, agriculture, infrastructure; port and airport operations; commerce; agricultural products)
and to 31 December 2018 for item V (the others). -/
def benefitValid (item : Int) (year : Nat) : Bool := if item ≥ 1 && item ≤ 4 then year ≤ 2032 else year ≤ 2018

structure IcmsOps where
  origin : Int := 0
  difal : Int := 0
  exports : Int := 0
  interstate : Int := 0
  value : Int := 0
  unread : Bool := false

def icmsOps (g : CanonGlobal) : IcmsOps :=
  let c := co g
  let st := TaxKernel.K.«icmsState».str c "SP"
  (arr (c.getObjValD TaxKernel.K.«icmsSales».name)).foldl (fun (acc : IcmsOps) s =>
    let amt := pos (TaxKernel.K.«amount».int s)
    let dest := TaxKernel.K.«destState».str s st
    let acc := { acc with value := acc.value + amt }
    if TaxKernel.K.«export».bool s then { acc with exports := acc.exports + amt }
    else if dest == st then
      let r := internalBp st (TaxKernel.K.«icmsInternalBp».int c (-1))
      if r < 0 then { acc with unread := true } else { acc with origin := acc.origin + bp amt r }
    else
      let r := interstateBp st dest (TaxKernel.K.«imported».bool s)
      let out := bp amt r
      let dif := if TaxKernel.K.«toConsumer».bool s then
          let rd := internalBp dest (TaxKernel.K.«destInternalBp».int s (-1))
          if rd < 0 then 0 else bp amt (pos (rd - r)) else 0
      { acc with origin := acc.origin + out, interstate := acc.interstate + out, difal := acc.difal + dif }) {}

def icmsF (y : Nat) : Family :=
  { name := "5111 ICMS on the company's own operations (optional inputs)", covers := [],
    run := fun _ g _ =>
      let c := co g
      if !TaxKernel.K.«icmsSales».has c then [] else
      let o := icmsOps g
      let credits := pos (TaxKernel.K.«icmsCredits».int c)
      let item := TaxKernel.K.«icmsBenefitItem».int c 1
      let presumed := if benefitValid item y then bp o.interstate (clamp 0 BP (TaxKernel.K.«icmsPresumedCreditBp».int c)) else 0
      let net := o.origin - credits - presumed
      -- accumulated credit: carried forward (LC 87 art. 24 III), except the part from exports, which may be
      -- transferred (LC 87 art. 25 § 1); the transferred part is booked as a refund
      let expShare := if o.value ≤ 0 then 0 else divR .down (credits * o.exports) o.value
      let gross := if net ≥ 0 then net else -(min (-net) expShare)
      let unpaid := if TaxKernel.K.«remitsTax».bool c true then 0 else pos gross
      let st := TaxKernel.K.«icmsState».str c "SP"
      [{ oecd := .vat, tax := s!"ICMS ({st}), own operations", event := "operations", level := .state, bearer := .entity,
         base := o.value, relieved := o.origin, gross, credit := unpaid, due := gross - unpaid,
         statute := s!"LC 87/1996 arts. 12 I, 13 § 1 I (tax inside its base), 19-20 (credits {credits}), 24 III, 25 § 1 (export credits transferable); CF art. 155 § 2 X a (exports); Resoluções do Senado 22/1989 (12 %, 7 %) and 13/2012 (4 % imported); Lei SP 6.374/1989 art. 34 I (18 %); presumed credit {presumed} (LC 160/2017 art. 3 § 2 item {item}, LC 186/2021, Convênio ICMS 190/2017; valid in {y}: {benefitValid item y})" ++
           (if unpaid > 0 then s!"; net tax {unpaid} not remitted by the registrant (remitsTax false)" else "") }] ++
      (if o.difal == 0 then [] else
        [flatCharge .vat "ICMS DIFAL (destination State)" o.difal (event := "operations") (level := .state)
          (statute := "CF art. 155 § 2 VII-VIII b (EC 87/2015), LC 190/2022: destination internal rate less the interstate rate, to the destination State")]) }

def icmsUnsupported (g : CanonGlobal) : List String :=
  let c := co g
  if !TaxKernel.K.«icmsSales».has c then [] else
  when (icmsOps g).unread "ICMS: internal sale in a State other than São Paulo without icmsInternalBp: not charged (grade C)"
  ++ ["ICMS own operations: tax substitution (ICMS-ST), FCP surcharges, import ICMS and the reductions of the RICMS not modelled; presumed credit applied to the interstate output ICMS"]

/-! ## Profit sharing (PLR) -/

/-- Lei 10.101/2000 art. 3 § 5 exclusive annual table, RFB values from May 2025 (also for 2026): 0 to 8,214.40; 7.5 %
to 9,922.28; 15 % to 13,167.00; 22.5 % to 16,380.38; 27.5 % above (centavos). January-April 2025: first band to 7,640.80. -/
def plrSched (late : Bool) : Schedule :=
  Schedule.ofList [(0, 0), (if late then 821440 else 764080, 750), (992228, 1500), (1316700, 2250), (1638038, 2750)]
def plrTax (late : Bool) (x : Int) : Int := divR .halfUp ((plrSched late).tax {} (pos x * 100)) 100

/-- Aggregate eligibility for a negotiated PLR, Lei 10.101/2000 arts. 2, 3 § 2. -/
def plrComplies (a : Json) : Bool := TaxKernel.K.«profitSharingAgreement».bool a true &&
  1 ≤ TaxKernel.K.«profitSharingPayments».int a 1 && TaxKernel.K.«profitSharingPayments».int a 1 ≤ 2

structure PlrSplit where
  qualified : Int
  remuneration : Int
  late : Bool

/-- Lei 10.101/2000 art. 2 §§ 8-9 (Lei 14.020/2020, effective in both 2025 and 2026):
"invalida exclusivamente os pagamentos feitos em desacordo com a norma", including
"os pagamentos excedentes ao segundo"; "mantém-se a validade dos demais pagamentos".
`profitSharingInstallments` is the complete chronological series for this employee/year;
its positive amounts and count must equal the aggregates. Each record supplies `month`
and optionally `year` (the assessment year by default). For the second payment the Boolean
`atLeastOneCalendarQuarterSincePrevious` supplies the legal interval fact; months alone
cannot establish that fact. Later payments lose classification irrespective of interval.
Official Senado compilation: norma/551977/publicacao/34619787, SHA-256
b9ab08e8a4ea0d63bf7afa50b33ce40d46cdf8751fab6c36692fa08b365a9730. -/
def plrSplit (a : Json) (y : Nat) : Option PlrSplit := Id.run do
  let total := pos (TaxKernel.K.«profitSharing».int a)
  let late : Bool := y ≥ 2026 || TaxKernel.K.«profitSharingMonth».int a 5 ≥ 5
  if !TaxKernel.K.«profitSharingAgreement».bool a true then
    return some { qualified := 0, remuneration := total, late := late }
  -- Lei 10.101 art. 2 §§ 8–9: an empty optional series supplies no extra installment facts.
  let emptySeries := match a.getObjValD TaxKernel.K.«profitSharingInstallments».name with
    | .arr ps => ps.isEmpty
    | _ => false
  if !TaxKernel.K.«profitSharingInstallments».has a || emptySeries then
    if plrComplies a then
      return some { qualified := total, remuneration := 0, late := late }
    else return none
  let payments := arr (a.getObjValD TaxKernel.K.«profitSharingInstallments».name)
  if payments.isEmpty || (payments.length : Int) != TaxKernel.K.«profitSharingPayments».int a 1 ||
      isum (payments.map (fun p => TaxKernel.K.«amount».int p (-1))) != total then return none
  let mut qualified : Int := 0
  let mut lastMonth : Int := 0
  let mut validLate : Bool := decide (y ≥ 2026)
  for (p, i) in payments.zipIdx do
    let amount := TaxKernel.K.«amount».int p (-1)
    let month := TaxKernel.K.«month».int p (-1)
    if amount <= 0 || month < 1 || month > 12 || month < lastMonth ||
        TaxKernel.K.«year».int p (y : Int) != (y : Int) then return none
    if i == 1 then
      match p.getObjVal? TaxKernel.K.«atLeastOneCalendarQuarterSincePrevious».name with
      | .ok (.bool _) => pure ()
      | _ => return none
    let eligible := i == 0 || (i == 1 && TaxKernel.K.«atLeastOneCalendarQuarterSincePrevious».bool p)
    if eligible then
      qualified := qualified + amount
      validLate := validLate || month ≥ 5
    lastMonth := month
  return some { qualified := qualified, remuneration := total - qualified, late := validLate }

/-- Lei 8.212/1991 art. 20, art. 28 I and § 9º "j" (held Planalto consolidation l8212cons.htm, SHA-256 f6360fe3...):
PLR paid outside Lei 10.101/2000 integrates the employee salário-de-contribuição under the year's INSS table
(`BrTax.inssAnnual` in 2025; `Y2026.inssAnnual26` under Portaria Interministerial MPS/MF 13/2026 in 2026). -/
def plrF (pitOf : List String → HouseholdLine → Int) (y : Nat) (inssOf : Int → Int := BrTax.inssAnnual) : Family :=
  { name := "1100 IR on profit sharing (PLR, optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      (adultsJ g).zipIdx.flatMap fun (a, i) =>
        if pos (TaxKernel.K.«profitSharing».int a) == 0 then [] else
        match plrSplit a y with
        | none => [] -- Lei 10.101 art. 2 § 8: incomplete installment facts are reported below.
        | some assessment =>
          let exclusive := if assessment.qualified <= 0 then [] else
            [charge .pit "IRRF sobre PLR (tabela exclusiva)" assessment.qualified id
              (fun _ => plrTax assessment.late assessment.qualified) (event := s!"adult {i + 1}")
              (statute := "Lei 10.101/2000 art. 2 §§ 8-9 and art. 3 §§ 5-7: qualified installments retain separate cumulative PLR taxation; Lei 8.212/1991 art. 28 § 9 j")]
          let x := assessment.remuneration
          exclusive ++ (if x <= 0 then [] else
            let w := (g.household.adults.getD i default).wages
            let addW (c : HouseholdLine) : HouseholdLine :=
              { c with adults := c.adults.zipIdx.map (fun (ad, k) => if k == i then { ad with wages := ad.wages + x } else ad),
                       raw := match (c.raw.getObjValD TaxKernel.K.«adults».name) with
                         | .arr xs => c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, k) =>
                             if k == i then aj.setObjVal! TaxKernel.K.«wages».name (toJson ((TaxKernel.K.«wages».int aj) + x)) else aj)).toArray)
                         | _ => c.raw }
            [charge .pit "IRPF on profit sharing paid outside Lei 10.101 (as remuneration)" x id
                (fun _ => pitOf args (addW g.household) - pitOf args g.household) (event := s!"adult {i + 1}")
                (statute := "Lei 10.101/2000 art. 2 §§ 8-9 and art. 3 caput, § 2: only payments without statutory classification enter the ordinary annual table"),
             charge .sscEmployee "INSS on profit sharing paid as remuneration" x id
                (fun _ => BrTax.toReais (inssOf (w + x) - inssOf w)) (event := s!"adult {i + 1}") (level := .social)
                (statute := "Lei 8.212/1991 arts. 20, 28 I (the § 9 j exclusion needs a PLR under Lei 10.101)" ++
                  (if y ≥ 2026 then "; 2026 INSS bands: Portaria Interministerial MPS/MF 13/2026" else ""))]) }

/-! ## ITCMD (São Paulo) -/

/-- UFESP (Lei SP 6.374/1989 art. 113): R$ 37.02 in 2025 (centavos); R$ 38.42 in 2026
(Comunicado SRE 15/2025, DOE 23.12.2025, matching `Y2026.Property.ufesp2026Cents`). -/
def ufesp (y : Nat) : Int := if y ≥ 2026 then 3842 else 3702

/-- Statutory value: the market value; immovables at least the IPTU value (art. 13 I, `assessed`); unlisted quotas or
shares not traded in the last 180 days at their book (patrimonial) value when given (art. 14 § 3, `bookValue`). -/
def itcmdBase (t : Json) : Int :=
  let v := pos (TaxKernel.K.«value».int t)
  let kind := TaxKernel.K.«assetKind».str t
  if kind == "unlistedShares" && TaxKernel.K.«bookValue».has t then pos (TaxKernel.K.«bookValue».int t)
  else if kind == "home" || kind == "realEstate" || kind == "land" then max v (TaxKernel.K.«assessed».int t (-1))
  else v

/-- Lei SP 10.705/2000 art. 16 rate (bp) and art. 6 II a gift limit (UFESP count). -/
def itcmdSpBp : Int := 400
def itcmdSpGiftUfesp : Int := 2500

def itcmdF (y : Nat) : Family :=
  { name := "4300 ITCMD (São Paulo, optional input)", id := some BrGlobal.FamilyIds.fam4300ItcmdSaoPauloOptionalInput, covers := [],
    run := fun _ g _ =>
      -- The 2025 Property family computes the same São Paulo transfer once, including
      -- the optional valuation facts. The 2026 dated model drops this optional family.
      if g.year == 2025 || g.entity == .company then [] else
      (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t, i) =>
        if !TaxKernel.K.«donorState».has t || TaxKernel.K.«donorState».str t != "SP" then [] else
        if TaxKernel.K.«pensionPlan».bool t && TaxKernel.K.«kind».str t == "inheritance" then
          [charge .estate "ITCMD (SP)" (pos (TaxKernel.K.«value».int t)) (fun _ => 0) (fun _ => 0) (event := s!"transfer {i + 1}") (level := .state)
            (statute := "STF Tema 1214 (RE 1.363.013, 2024): no ITCMD on VGBL/PGBL amounts paid to beneficiaries on the holder's death")]
        else
          let b := itcmdBase t
          let gift := TaxKernel.K.«kind».str t == "gift"
          let ex := if gift && b ≤ itcmdSpGiftUfesp * ufesp y / 100 then b else 0
          [charge .estate "ITCMD (SP)" b (fun x => pos (x - ex)) (fun x => bp x itcmdSpBp) (event := s!"transfer {i + 1}") (level := .state)
            (statute := "Lei SP 10.705/2000 art. 16 (4 %), art. 9 (valor venal), art. 13 I (IPTU value floor), art. 14 § 3 (unlisted quotas at book value), art. 6 II a (gift up to 2,500 UFESP exempt)")] }

def itcmdUnsupported (g : CanonGlobal) : List String :=
  let ts := arr (g.raw.getObjValD TaxKernel.K.«transfers».name)
  when (ts.any fun t => TaxKernel.K.«donorState».has t && TaxKernel.K.«donorState».str t != "SP") "ITCMD of a State other than São Paulo: not modelled (grade C)"
  ++ when (ts.any fun t => TaxKernel.K.«donorState».str t == "SP") "ITCMD (SP): full valuation, estate and payment facts are required for conditional exemptions; other-State and foreign nexus are not inferred"

/-! ## ITBI on property contributed to a company's capital -/

def contrib (p : Json) : Bool := TaxKernel.K.«contributionInKind».bool p

/-- CF art. 156 § 2 I: no ITBI on property contributed to a legal person's capital, unless the acquirer's main activity is
buying, selling or letting immovables (CTN art. 37: more than 50 % of its revenue); STF Tema 796: the immunity covers
only the value credited to capital (`capitalCredited`), the excess is taxable. -/
def itbiContribF : Family :=
  { name := "4400 ITBI on contributions to capital (optional input)", covers := [],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p, i) =>
        if !contrib p then [] else
        let price := pos (TaxKernel.K.«price».int p)
        let ass := TaxKernel.K.«assessed».int p (-1)
        let b := max price ass
        let immune := if TaxKernel.K.«acquirerRealEstateActivity».bool p then 0 else min b (pos (TaxKernel.K.«capitalCredited».int p price))
        [charge .transactions "ITBI (São Paulo)" b (fun x => pos (x - immune)) (fun x => bp x 300) (event := s!"purchase {i + 1}") (level := .local)
          (statute := "Lei SP 11.154/1991 art. 10 II (3 %); CF art. 156 § 2 I and CTN art. 37 (contribution to capital immune unless real-estate activity); STF Tema 796 (immunity limited to the value credited to capital)")] }

/-- The 2025 ITBI family runs on the purchases that are not contributions to capital. -/
def withoutContrib (g : CanonGlobal) : CanonGlobal :=
  let ps := arr (g.raw.getObjValD TaxKernel.K.«purchases».name)
  if !(ps.any contrib) || ps.length != g.purchases.length then g else
  { g with purchases := ((g.purchases.zip ps).filter fun (_, p) => !contrib p).map (·.1) }

/-! ## Lucro presumido and goodwill (IRPJ, CSLL) -/

/-- Lei 9.249/1995 art. 15 caput & § 1 (IRPJ) and art. 20 (CSLL) presumption percentages, bp.
Held Planalto copy `wb20261020194523_l9249.htm`, SHA-256 265cd7ba91f3291dcb72eed4dfa80258bde73efe7a33993d6f94fe01bc50aad6. -/
def presumedPct (act : String) : Int × Int :=
  match act with
  | "commerce" | "retail" | "domesticTrade" | "industry" | "goods" | "cargoTransport" => (800, 1200)
  | "transport" => (1600, 1200)
  | "fuelResale" => (160, 1200)
  | _ => (3200, 3200)   -- services in general, including letting own immovables (art. 15 § 1 III a)

/-- `regime` (top-level or `company.regime`) is an asserted company election; the older company flag
(including `CxeConcepts` alias `turnoverRegime`) is retained as an alternate input.
Lei 9.718/1998 art. 13 § 1: “A opção pela tributação com base no lucro presumido será definitiva
em relação a todo o ano-calendário.” Held Planalto text archived 2025-07-02:
https://www.planalto.gov.br/ccivil_03/leis/l9718.htm
SHA-256 9b269341c436b9eff5bdaed651ccc5bb427156d705efb337f851781592d606af. -/
def presumidoRegime (g : CanonGlobal) : Bool :=
  TaxKernel.K.«regime».str g.raw == "lucroPresumido" || TaxKernel.K.«regime».str (co g) == "lucroPresumido"

def presumidoSelected (g : CanonGlobal) : Bool :=
  flagged g "lucroPresumido" || presumidoRegime g

/-- Lei 9.718/1998 art. 14 I (redação Lei 12.814/2013) & II (held Planalto copy `americas/br/law/l9718.txt`,
https://www.planalto.gov.br/ccivil_03/leis/l9718.htm, archived 2025-07-02,
SHA-256 9b269341c436b9eff5bdaed651ccc5bb427156d705efb337f851781592d606af; in force 2025 & 2026):
obligatory lucro real (ineligible for lucro presumido) if:
- I: "cuja receita total no ano-calendário anterior seja superior ao limite de R$ 78.000.000,00
  (setenta e oito milhões de reais) ou proporcional ao número de meses do período, quando inferior a 12 (doze) meses"
  (R$ 6,500,000 × priorYearMonths, default 12 -> R$ 78,000,000);
- II: "cujas atividades sejam de bancos comerciais, bancos de investimentos, bancos de desenvolvimento,
  caixas econômicas, sociedades de crédito, financiamento e investimento, ... empresas de seguros privados
  e de capitalização ..." (modeled for flags strictly inside art. 14 II: `csllLc105I` and `csllArt3IIC`;
  art. 14 III–VII and mixed classes not modeled unless asserted). -/
def presumidoLimit (coJ : Json) : Int :=
  6500000 * max 1 (min 12 (TaxKernel.K.«priorYearMonths».int coJ 12))

def presumidoBarredArt14II (co : Company) : Bool :=
  BrGlobal.Corporate.csllLc105I co || BrGlobal.Corporate.csllArt3IIC co

def presumido (g : CanonGlobal) : Bool := g.entity == .company && presumidoSelected g
  && !presumidoBarredArt14II g.company
  && TaxKernel.K.«priorYearRevenue».int (co g) g.company.turnover ≤ presumidoLimit (co g)

/-- Lei 9.249/1995 art. 3 § 1 & Lei 9.430/1996 art. 2 § 3: internal divisions of one legal entity
do not form separate taxpayers. When `company.divisions` is provided on an unaggregated company
record (`profit = turnover = payroll = 0`), aggregate each division's figures into the single
legal-entity assessment before computing IRPJ, CSLL, employer social contributions and lucro presumido. -/
def aggregateDivisions (g : CanonGlobal) : CanonGlobal :=
  let ds := arr ((co g).getObjValD TaxKernel.K.«divisions».name)
  if g.entity != .company || ds.isEmpty || g.company.profit != 0 || g.company.turnover != 0 || g.company.payroll != 0 then g
  else
    let sumF (k : String) : Int := ds.foldl (fun acc d => acc + intField d k 0) 0
    { g with company :=
        { g.company with
            profit := sumF "profit"
            turnover := sumF "turnover"
            payroll := sumF "payroll"
            addBacks := g.company.addBacks + sumF "addBacks"
            exemptIncome := g.company.exemptIncome + sumF "exemptIncome"
            dividendsReceived := g.company.dividendsReceived + sumF "dividendsReceived"
            lossesForward := g.company.lossesForward + sumF "lossesForward"
            interestExpense := g.company.interestExpense + sumF "interestExpense" } }

/-- LC 224/2025 art. 4 §§ 4 VII, 5 I-II & art. 14 I a, III (DOU 26.12.2025 Edição extra; held Planalto copy
`wb20261019021555_lcp224.htm`, SHA-256 9089eb699ad44380aad9c0e69a442409d8a3f5643b589ab96286189f903a3bc5):
"acréscimo de 10% (dez por cento) nos percentuais de presunção" on gross revenue exceeding R$ 5,000,000
in the calendar year, with § 5 I: "o limite proporcionalmente a cada período de apuração no ano,
permitido o ajuste nos períodos seguintes" (R$ 5,000,000 × months / 12: R$ 1,250,000 per quarter,
R$ 2,500,000 per 6 months, R$ 5,000,000 per 12 months). In force 2026:
- IRPJ from 1 Jan 2026 per art. 14 III ("a partir de 1º de janeiro de 2026, em relação aos demais dispositivos");
- CSLL from 1 Apr 2026 per art. 14 I "a" ("a partir do primeiro dia do quarto mês subsequente ao de sua publicação"):
  0 uplift in Jan–Mar 2026 (`apr = false`), 9/12 on an annual 12-month 2026 assessment (`apr = true, m = 12`),
  and full uplift on a post-April sub-annual 2026 assessment (`apr = true, m < 12`); 2025 unchanged (no uplift). -/
def presumedBase (y : Nat) (rev pct : Int) (csll : Bool) (months : Int := 12) (divisor : Int := 1) (apr : Bool := true) : Int :=
  let m := max 0 (min 12 months)
  let d := max 1 divisor
  let limit := divR .down (5000000 * m) (12 * d)
  let above := pos (rev - limit)
  let extra := if y ≥ 2026 then bp above (pct / 10) else 0
  let csllExtra := if !apr then 0 else if m == 12 then divR .down (extra * 9) 12 else extra
  bp rev pct + (if y == 2026 && csll then csllExtra else extra)

/-- Lei 7.689/1988 art. 3º I, II-B "a", III (held Planalto copy `y2026/research/src/br/wb20261003221443_l7689.htm`,
capture 2026-10-03, SHA-256 7b4212b81f9cbf652707da4f7b163519e1480112aca39697f8829143d1b27822) &
LC 224/2025 arts. 7º, 14 I "b" (DOU 26.12.2025 Edição extra, held Planalto copy `y2026/research/src/br/wb20261019021555_lcp224.htm`,
capture 2026-10-19, SHA-256 9089eb699ad44380aad9c0e69a442409d8a3f5643b589ab96286189f903a3bc5):
CSLL statutory rates by legal class also apply on the lucro presumido base (Lei 9.249/1995 art. 20)
for classes not barred by Lei 9.718/1998 art. 14 II:
- `csllArt3I` (e.g. LC 105 art. 1 § 1 VI credit-card administrators): 15 % in 2025 & 2026 (art. 3º I);
- `csllArt3IIB` (payment institutions Lei 12.865/2013 & LC 105 art. 1 § 1 VIII, XI–XIII): 9 % in 2025 &
  Jan–Mar 2026 (art. 3º III), 12 % from 1 Apr 2026 through 31 Dec 2027 (art. 3º II-B "a", LC 224/2025 arts. 7º, 14 I "b");
- general companies: 9 % (art. 3º III). -/
def presumidoCsllBp (y : Nat) (apr : Bool) (co : Company) : Int :=
  if BrGlobal.Corporate.csllArt3I co then 1500
  else if y ≥ 2026 && apr && BrGlobal.Corporate.csllArt3IIB co then 1200
  else 900

def presumidoCsllStatute (y : Nat) (apr : Bool) (co : Company) : String :=
  let base :=
    if BrGlobal.Corporate.csllArt3I co then
      "Lei 7.689/1988 art. 3 I (15 % for expressly qualified art. 3 I entity not barred by Lei 9.718/1998 art. 14 II), Lei 9.249/1995 art. 20"
    else if y ≥ 2026 && apr && BrGlobal.Corporate.csllArt3IIB co then
      "Lei 7.689/1988 art. 3 II-B a (LC 224/2025 arts. 7, 14 I b: 12 % from 1 Apr 2026 through 31 Dec 2027 for payment institution / LC 105 art. 1 § 1 VIII, XI-XIII), Lei 9.249/1995 art. 20"
    else if y ≥ 2026 && !apr && BrGlobal.Corporate.csllArt3IIB co then
      "Lei 7.689/1988 art. 3 III (9 % in Jan-Mar 2026 prior to LC 224/2025 art. 7 effect on 1 Apr 2026 per art. 14 I b), Lei 9.249/1995 art. 20"
    else "Lei 7.689/1988 art. 3 III (9 %), Lei 9.249/1995 art. 20"
  base ++
    if y == 2026 && !apr then "; LC 224/2025 art. 4 §§ 4 VII, 5 I not yet in effect for CSLL in Jan-Mar 2026 (effective 1 Apr 2026 per art. 14 I a)"
    else if y == 2026 then "; LC 224/2025 art. 4 §§ 4 VII, 5 I (+10 % above R$ 5 million/year prorated, effective for CSLL from 1 Apr 2026 per art. 14 I a)"
    else if y > 2026 then "; LC 224/2025 art. 4 §§ 4 VII, 5 I (+10 % above R$ 5 million/year prorated)"
    else "" 

/-- Lei 9.249/1995 art. 3 caput (15 %) and § 1 (adicional 10 %), in bp. -/
def irpjBp : Int := 1500
def irpjAdicionalBp : Int := 1000

def presumidoFVersion (y : Nat) (apr : Bool) : Family :=
  { name := "1200 IRPJ and CSLL, lucro presumido (optional input)", covers := [],
    run := fun _ g0 _ =>
      let g := aggregateDivisions g0
      if !presumido g then [] else
      let c := co g
      let rev := pos g.company.turnover
      -- Lei 9.249/1995 arts. 15 caput and 20: “percentual de 8% (oito por cento)
      -- sobre a receita bruta” and “corresponderá a 12% (doze por cento) sobre a receita bruta”.
      -- Held Planalto consolidation, file dated 2026-11-25 and read 2026-11-26, https://www.planalto.gov.br/ccivil_03/leis/l9249.htm,
      -- SHA-256 769a3bbf8483df6a37c4e6d03b48c203cb851ed57ee602b814f18cd0124e8083.
      -- Explicit regime election without an activity uses the 8%/12% general rule; legacy flag uses services.
      let defaultAct := if presumidoRegime g then "commerce" else "services"
      let act := TaxKernel.K.«presumidoActivity».str c (TaxKernel.K.«businessActivity».str c defaultAct)
      let (pI, pC) := presumedPct act
      let other := pos (TaxKernel.K.«presumidoOtherIncome».int c)
      -- Lei 9.249/1995 art. 3 §§ 1-2 & Lei 9.430/1996 arts. 1, 25-26: assessment-period months
      -- (default 12, clamped 0..12) and single-entity divisionCount scale both the R$ 20,000/month
      -- IRPJ adicional band and the 2026 LC 224/2025 art. 4 § 5 I R$ 5,000,000/year threshold.
      let months := BrGlobal.Corporate.adicionalMonths g
      let div := BrGlobal.Corporate.adicionalDivisor g
      let bI := presumedBase y rev pI false months div apr + other
      let bC := presumedBase y rev pC true months div apr + other
      let thr := BrGlobal.Corporate.adicionalThreshold g
      let csllRate := presumidoCsllBp y apr g.company
      [charge .cit "IRPJ" bI id (fun b => bp b irpjBp + bp (pos (b - thr)) irpjAdicionalBp) (chargeId := some BrGlobal.ChargeIds.irpjPresumido)
         (statute := "Lei 9.249/1995 arts. 3 §§ 1-2, 15 § 1 (presumed profit; adicional above R$ 20.000/month), Lei 9.430/1996 arts. 1, 25-26 (quarterly/period assessment; other income in full); Lei 9.718/1998 art. 13 (revenue up to R$ 78 million)" ++ (if y ≥ 2026 then "; LC 224/2025 art. 4 §§ 4 VII, 5 I (+10 % above R$ 5 million/year, prorated by assessment period)" else "")),
       charge .cit "CSLL" bC id (fun b => bp b csllRate) (statute := presumidoCsllStatute y apr g.company) (chargeId := some BrGlobal.ChargeIds.csll),
       charge .vat "PIS/COFINS (cumulativo)" rev id (fun b => bp b 365)
         (statute := "Lei 9.718/1998 arts. 2-3, 8 (0,65 % + 3 %); Lei 10.637/2002 art. 8 II, Lei 10.833/2003 art. 10 II (presumed-profit companies stay cumulative)")] }

def presumidoF (y : Nat) : Family :=
  if y ≥ 2026 then
    Family.dated "1200 IRPJ and CSLL, lucro presumido (optional input)" []
      (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), presumidoFVersion y false), ((TaxKernel.Global.CalDay.ymd 2026 4 1), presumidoFVersion y true)])
  else presumidoFVersion y false

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-- Lei 12.973/2014 arts. 20, 22, 25: after the merger the goodwill (ágio por rentabilidade futura) may be excluded at
most 1/60 a month, only when the acquisition was between independent parties and the appraisal report was filed. -/
def goodwillDeduction (g : CanonGlobal) : Int :=
  let m := (co g).getObjValD TaxKernel.K.«mergerGoodwill».name
  if !TaxKernel.K.«mergerGoodwill».has (co g) then 0 else
  -- `goodwillRuleBefore2015`: Lei 9.532/1997 arts. 7-8 (before Lei 12.973/2014): no related-party or appraisal-filing condition
  if !(TaxKernel.K.«goodwillRuleBefore2015».bool (co g) || lawBeforeD g "2015-01-01") && (TaxKernel.K.«relatedParties».bool m || !TaxKernel.K.«appraisalFiled».bool m true) then 0 else
  divR .down (pos (TaxKernel.K.«amount».int m) * clamp 0 12 (TaxKernel.K.«months».int m 12)) 60

def adjProfit (g : CanonGlobal) : CanonGlobal :=
  let d := goodwillDeduction g
  if d == 0 then g else { g with company := { g.company with profit := g.company.profit - d } }

/-! ## Foreign controlled entities and funds (Lei 14.754/2023) -/

def kindOf (i : Json) : String := TaxKernel.K.«kind».str i

/-- Lei 11.033/2004 art. 3º III e § 1º I-III (Senado current compilation `l11033_senado_current.html`,
SHA-256 e7256d570e3e2ecbfa6d990781415101c66513012da12f8ea8de2a765cd179b1, in force for 2025 and 2026):
FII distributions to individuals are exempt only when:
- art. 3º III: listed/traded exclusively on exchange or organized OTC (`listed`, default true);
- § 1º I (Lei 14.754/2023): "no mínimo, 100 (cem) cotistas" (`quotaholders ≥ 100`);
- § 1º II (Lei 14.130/2021): individual holder does not hold "10% (dez por cento) ou mais" of quotas
  (`quotaholderShareBp`/`individualHoldingBp < 1000`) nor have right to "rendimento superior a 10%"
  (`quotaholderIncomeShareBp ≤ 1000`);
- § 1º III (Lei 14.754/2023): related individuals do not hold "30% (trinta por cento) ou mais" of quotas
  (`relatedHoldingBp < 3000`) nor have right to "rendimento superior a 30%" (`relatedIncomeShareBp ≤ 3000`).
Absent optional share fields default to 0 (preserving backward compatibility on existing FII inputs). -/
def fiiExempt (inc : Json) : Bool :=
  let indivQuota := TaxKernel.K.«quotaholderShareBp».int inc (TaxKernel.K.«individualHoldingBp».int inc 0)
  let indivInc := TaxKernel.K.«quotaholderIncomeShareBp».int inc 0
  let relQuota := TaxKernel.K.«relatedHoldingBp».int inc 0
  let relInc := TaxKernel.K.«relatedIncomeShareBp».int inc 0
  TaxKernel.K.«quotaholders».int inc 0 ≥ 100 && TaxKernel.K.«listed».bool inc true &&
    indivQuota < 1000 && indivInc ≤ 1000 &&
    relQuota < 3000 && relInc ≤ 3000

def fundCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).zipIdx.flatMap fun (inc, i) =>
    let amt := pos (TaxKernel.K.«amount».int inc)
    let dist := pos (TaxKernel.K.«distributed».int inc)
    let ev := s!"income {i + 1}"
    if kindOf inc == "controlledEntityProfit" then
      let annual := TaxKernel.K.«lowTaxJurisdiction».bool inc || TaxKernel.K.«activeIncomeBp».int inc 0 < 6000
      let b := if annual then amt else dist
      [charge .pit "IRPF, entidade controlada no exterior" b id (fun x => bp x 1500) (event := ev)
        (statute := if annual then "Lei 14.754/2023 art. 5 caput and § 5 (favoured jurisdiction or own active income under 60 %): profit taxed on 31 December, art. 2 § 1 (15 %)"
                    else "Lei 14.754/2023 art. 5 § 5 not met (active income at least 60 %, not a favoured jurisdiction): taxed when distributed, arts. 2 § 1, 3 (15 %)")]
    else if kindOf inc == "fundIncome" then
      let t := TaxKernel.K.«fundType».str inc "standard"
      if t == "investmentEntityFip" then
        [charge .pit "IRRF, FIP entidade de investimento" dist id (fun x => bp x 1500) (event := ev)
          (statute := "Lei 14.754/2023 arts. 18 I, 23, 24 (15 % on distribution, amortisation or redemption; § 1: no periodic taxation)")]
      else if t == "fii" then
        let exempt := fiiExempt inc
        [charge .pit "IRRF, FII distributions" dist (fun x => if exempt then 0 else x) (fun x => bp x 2000) (event := ev)
          (statute := "Lei 11.033/2004 art. 3º III, § 1º I-III (Lei 14.130/2021; Lei 14.754/2023 art. 41): exempt when listed, at least 100 quotaholders, individual holding < 10 % and income right ≤ 10 %, related holders < 30 % and income right ≤ 30 %; else 20 % (Lei 8.668/1993 art. 17)")]
      else
        [charge .pit "IRRF come-cotas" amt id (fun x => bp x (if TaxKernel.K.«shortTerm».bool inc then 2000 else 1500)) (event := ev)
          (statute := "Lei 14.754/2023 arts. 17 I-II, § 1 (open and closed funds: last working day of May and November, 15 %; 20 % short-term funds)")]
    else []

def fundF : Family :=
  { name := "1100 foreign controlled entities and funds (optional input)", covers := [],
    run := fun _ g _ => if g.entity == .company then [] else fundCharges g }

/-! ## Interest received by individuals: income tax withheld at source as the final tax -/

/-- Lei 9.249/1995 art. 9 § 2: juros sobre capital próprio 15 %; 17,5 % from 1 January 2026 (LC 224/2025 art. 8, in
force under its art. 14 III). -/
def jcpBp (y : Nat) : Int := if y ≥ 2026 then 1750 else 1500
/-- The top-level incomePayers record is the documented input. Older nested inputs are also read. -/
def interestMeta (g : CanonGlobal) : Json :=
  if TaxKernel.K.«incomePayers».has g.raw then (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  else (g.household.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name

/-- Lei 11.033/2004 art. 1 I-IV: "até 180 dias" 22,5 %; "de 181 dias até 360 dias" 20 %;
"de 361 dias até 720 dias" 17,5 %; "acima de 720 dias" 15 %. Both 2025 and 2026.
`fixedIncome` asserts an application within that article; `companyLoan` asserts an individual-to-company
loan within Receita IRPF 2026 question 230. A payer label alone does not establish either class.
`jcp` asserts qualified equity remuneration to a shareholder under Lei 9.249 art. 9 § 2.
`brSavingsDeposit` asserts a qualifying Brazilian savings deposit account held by the individual;
`brDER` a qualifying Depósito Especial Remunerado; `brMortgageLetter` a qualifying letra hipotecária.
Lei 8.981/1995 art. 68 III: "rendimentos auferidos por pessoa física em contas de depósitos de poupança,
de Depósitos Especiais Remunerados (DER) e sobre os juros produzidos por letras hipotecárias". -/
def jurosRate (y : Nat) (j : Json) : Option (Int × String) :=
  let c := TaxKernel.K.«class».str j
  let p := TaxKernel.K.«payer».str j
  let term := TaxKernel.K.«termDays».int j 0
  if c == "brSavingsDeposit" && p == "bank" then
    some (0, "Lei 8.981/1995 art. 68 III: rendimentos auferidos por pessoa física em contas de depósitos de poupança isentos")
  else if c == "brDER" || c == "brMortgageLetter" then
    some (0, "Lei 8.981/1995 art. 68 III: rendimentos de DER e juros de letras hipotecárias de pessoa física isentos")
  else if c == "jcp" && p == "company" then
    some (jcpBp y, "Lei 9.249/1995 art. 9 § 2 (JCP 15 % in 2025; LC 224/2025 arts. 8, 14 III: 17.5 % from 2026)")
  else if (c == "fixedIncome" || (c == "companyLoan" && p == "company")) && term > 0 then
    some ((if term ≤ 180 then 2250 else if term ≤ 360 then 2000 else if term ≤ 720 then 1750 else 1500),
      "Lei 11.033/2004 art. 1 I-IV (22.5 % up to 180 days; 20 % 181-360; 17.5 % 361-720; 15 % above 720)")
  else none

def interestRecords (g : CanonGlobal) : List Json :=
  (arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).filter (fun i => kindOf i == "interest")

def jurosF (y : Nat) : Family :=
  { name := "1100 IRRF exclusiva sobre juros (pessoa física)", covers := [],
    run := fun _ g _ => if g.entity == .company then [] else
      let hp := interestMeta g
      let items : List (Json × Int) :=
        (if g.household.interest > 0 && TaxKernel.K.«singleSource».bool hp then [(hp, g.household.interest)] else [])
        ++ (interestRecords g).map (fun j => (j, TaxKernel.K.«amount».int j))
      items.zipIdx.filterMap fun ((j, x), i) =>
        if x ≤ 0 then none else
        match jurosRate y j with
        | none => none
        | some (rate, provision) =>
          some (flatCharge .pit
            (if TaxKernel.K.«class».str j == "brSavingsDeposit" then "Isenção de IR sobre rendimentos de poupança"
             else if TaxKernel.K.«class».str j == "brDER" then "Isenção de IR sobre rendimentos de DER"
             else if TaxKernel.K.«class».str j == "brMortgageLetter" then "Isenção de IR sobre juros de letras hipotecárias"
             else if TaxKernel.K.«class».str j == "jcp" then "IRRF sobre juros sobre capital próprio"
             else "IRRF sobre rendimentos de aplicações financeiras")
            (x * rate / 10000) (base := x) (event := s!"interest {i + 1}") (statute := provision)) }

def jurosUnsupported (y : Nat) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    let hp := interestMeta g
    let aggregate := when (g.household.interest > 0 &&
      (!TaxKernel.K.«singleSource».bool hp || (jurosRate y hp).isNone))
      "interest aggregate: withholding uncomputed; one qualifying income class, payer and term (where applicable) must be established"
    let records := (interestRecords g).zipIdx.filterMap fun (j, i) =>
      if TaxKernel.K.«amount».int j > 0 && (jurosRate y j).isNone then
        some s!"interest record {i + 1}: withholding uncomputed; qualifying class, payer and term (where applicable) need separate facts"
      else none
    aggregate ++ records

/-! ## The model wrapper -/

def keyed (g : CanonGlobal) : Bool :=
  TaxKernel.K.«icmsSales».has (co g) || presumido g || TaxKernel.K.«mergerGoodwill».has (co g) || TaxKernel.K.«divisions».has (co g)
  || (adultsJ g).any (fun a => TaxKernel.K.«profitSharing».has a)
  || (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).any (fun t => TaxKernel.K.«donorState».has t)
  || (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).any contrib
  || (arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).any (fun i => kindOf i == "controlledEntityProfit" || kindOf i == "fundIncome")

/-- Lei 8.212/1991 art. 22 I-II, § 2º, art. 28 I and § 9º "j"; Lei 9.424/1996 art. 15;
Lei 10.101/2000 arts. 2º-3º: profit sharing paid outside Lei 10.101/2000 integrates the single
employer remuneration base (*total das remunerações*). -/
def addPlrRemuneration (y : Nat) (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then g else
  let rems := (adultsJ g).map fun a =>
    if pos (TaxKernel.K.«profitSharing».int a) == 0 then 0
    else match plrSplit a y with | some s => pos s.remuneration | none => 0
  if rems.all (· == 0) then g else
  { g with household := { g.household with
      adults := g.household.adults.zipIdx.map fun (ad, i) =>
        { ad with wages := ad.wages + rems.getD i 0 } } }

/-- Existing families seen through the optional inputs: the IRPJ family on single-entity aggregated
divisions and profit after the goodwill exclusion (and without its IRPJ/CSLL under lucro presumido);
employer payroll families on aggregated divisions and total remuneration including non-qualifying PLR;
the ITBI family without contributions to capital. -/
def wrapFam (y : Nat) (f : Family) : Family :=
  if (f.id == some BrGlobal.FamilyIds.fam1200Irpj) then
    { f with run := fun a g p =>
        if !keyed g then f.run a g p else
        let g' := aggregateDivisions g
        let cs := f.run a (adjProfit g') p
        if presumido g' then cs.filter (fun ch => !BrGlobal.ChargeIds.isIrpj ch && !BrGlobal.ChargeIds.isCsll ch) else cs }
  else if (f.id == some BrGlobal.FamilyIds.fam2200ContribuicaoPatronalLei8212Art22I)
      || f.id == some BrGlobal.FamilyIds.fam2200RatGilratLei8212Art22IiA
      || (f.id == some BrGlobal.FamilyIds.fam3000SalarioEducacaoLei9424Art15) then
    { f with run := fun a g p =>
        let g1 := if !TaxKernel.K.«divisions».has (co g) then g else aggregateDivisions g
        f.run a (addPlrRemuneration y g1) p }
  else if f.id == some BrGlobal.FamilyIds.fam4400ItbiSaoPaulo then
    { f with run := fun a g p => if !keyed g then f.run a g p else f.run a (withoutContrib g) p }
  else f

/-- RIOF art. 23 III: a policy explicitly classified as rural insurance is exempt.
The generated K3 insurance family covers other, health, life and VGBL document classes; this
country-owned rule handles the separate rural class on both 2025 and 2026 keys. -/
def ruralInsuranceRecords : List RecordLevy :=
  [{ list := .documents, oecd := .goodsOther, tax := "IOF-Seguros", kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«class» ["rural"]], rate := { bands := [{ rateNum := 0 }], rateDen := 10000 },
     statute := "RIOF (Decreto 6.306/2007) art. 23 III: isenta do IOF a operação de seguro rural" }]

def ruralInsuranceRecordF : Family :=
  recordLevyFamily "5120 IOF-Seguros rural policy (country input)" ruralInsuranceRecords

/-- Lei 8.212/1991 art. 22 § 1: for the named institution classes, "além das contribuições
referidas neste artigo e no art. 23, é devida a contribuição adicional de dois vírgula cinco por
cento sobre a base de cálculo definida nos incisos I e III deste artigo". Section 2 says
"Não integram a remuneração as parcelas de que trata o § 9º do art. 28". The explicit class
asserts membership in that statutory list; the base flag asserts exclusion of those parcels;
ordinary excludes unmodelled special regimes. -/
def financialEmployerF : Family :=
  { name := "2200 additional contribution for art. 22 § 1 institutions", covers := [.sscEmployer],
    run := fun _ g0 _ =>
      let g := aggregateDivisions g0 -- Lei 8.212/1991 art. 22 caput, I, III & § 1º (single entity across divisions)
      if g.entity != .company then [] else
      let c := g.raw.getObjValD TaxKernel.K.«company».name
      let taxable := pos g.company.payroll + BrGlobal.Social.insuredIndividualServicePaid g
      if !TaxKernel.K.«art22Para1Institution».bool c || !TaxKernel.K.«art22Para1TaxableBaseConfirmed».bool c
          || !BrGlobal.Social.contractorEligible g || taxable <= 0 then [] else
      [charge .sscEmployer "Contribuição adicional de instituição do art. 22 § 1 (2,5 %)"
        taxable id (fun x => divR .down (x * 250) BP)
        (event := "art. 22 para. 1 remuneration") (level := .social) (bearer := .employer)
        (statute := "Lei 8.212/1991 art. 22 § 1: 2.5 % additional on bases under I and III for listed institutions; ordinary regime asserted")] }

def financialEmployerUnsupported (g0 : CanonGlobal) : List String :=
  let g := aggregateDivisions g0 -- Lei 8.212/1991 art. 22 caput, I, III & § 1º
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  when (g.entity == .company && TaxKernel.K.«art22Para1Institution».bool c &&
    (g.company.payroll > 0 || BrGlobal.Social.insuredIndividualServicePaid g > 0) &&
    (!BrGlobal.Social.contractorEligible g || !TaxKernel.K.«art22Para1TaxableBaseConfirmed».bool c))
    "art. 22 § 1 additional employer contribution: ordinary regime and taxable-base exclusions under art. 22 § 2 must be established; special-regime or unconfirmed base not computed"

/-- Lei 11.033/2004 art. 2 I-II: "20% ... operação day trade" and "15% ... demais hipóteses";
art. 3 I: spot-share gains of an individual are "isentos" when the month's share disposals are
"igual ou inferior a R$ 20.000,00". A record asserts a complete, loss-adjusted month of Brazilian
exchange share trades. Other exchanges, derivatives and incomplete months are not assigned a rate. -/
def stockTradingMonths (g : CanonGlobal) : List Json := arr (g.raw.getObjValD TaxKernel.K.«stockTradingMonths».name)

def stockMonthValid (y : Nat) (rs : List Json) (j : Json) : Bool :=
  let cls := TaxKernel.K.«class».str j
  let yr := TaxKernel.K.«year».int j 0
  let mon := TaxKernel.K.«month».int j 0
  let sales := TaxKernel.K.«monthlyShareSales».int j (-1)
  let gain := TaxKernel.K.«netGain».int j 0
  let duplicates := (rs.filter fun k => TaxKernel.K.«year».int k 0 == yr && TaxKernel.K.«month».int k 0 == mon
    && TaxKernel.K.«class».str k == cls).length
  TaxKernel.K.«market».str j == "BRStockExchange" && yr == Int.ofNat y && mon >= 1 && mon <= 12
    && TaxKernel.K.«complete».bool j && TaxKernel.K.«netGainAfterCarryforward».bool j && duplicates == 1
    && ((cls == "spotShares" && sales > 0 && sales >= pos gain) || cls == "dayTradeShares")

def stockMonthF (y : Nat) : Family :=
  { name := "1100 monthly Brazilian exchange share gains", covers := [],
    run := fun _ g _ =>
      if g.entity == .company || g.household.capitalGains > 0 then [] else
      let rs := stockTradingMonths g
      rs.zipIdx.filterMap fun (j, i) =>
        let gain := TaxKernel.K.«netGain».int j 0
        if !stockMonthValid y rs j || gain <= 0 then none else
        let cls := TaxKernel.K.«class».str j
        let exempt := cls == "spotShares" && TaxKernel.K.«monthlyShareSales».int j 0 <= 20000
        let rate : Int := if exempt then 0 else if cls == "dayTradeShares" then 2000 else 1500
        some (flatCharge .pit
          (if exempt then "Isenção de IR sobre ganhos em ações no mercado à vista"
           else if cls == "dayTradeShares" then "IR sobre ganho líquido em day trade"
           else "IR sobre ganho líquido em ações no mercado à vista")
          (gain * rate / 10000) (base := gain) (event := s!"stock month {i + 1}")
          (statute := if exempt then "Lei 11.033/2004 art. 3 I: ganho líquido isento se alienações mensais de ações <= R$ 20.000"
            else if cls == "dayTradeShares" then "Lei 11.033/2004 art. 2 I: 20 % sobre ganho líquido em day trade"
            else "Lei 11.033/2004 art. 2 II: 15 % sobre demais ganhos líquidos em bolsa")) }

def stockMonthUnsupported (y : Nat) (g : CanonGlobal) : List String :=
  let rs := stockTradingMonths g
  let overlap := when (g.entity != .company && g.household.capitalGains > 0 && !rs.isEmpty)
    "stockTradingMonths: not added to a positive household.capitalGains aggregate without separate-source identity"
  let invalid := rs.zipIdx.filterMap fun (j, i) =>
    if g.entity == .company then none
    else if !stockMonthValid y rs j then
      some s!"stock trading month {i + 1}: Brazilian exchange share class, single complete year-month, net gain after loss carryforward and spot-share monthly sales need explicit facts"
    else if TaxKernel.K.«netGain».int j 0 < 0 then
      some s!"stock trading month {i + 1}: negative net gain carryforward is not computed"
    else none
  overlap ++ invalid

/- Lei 9.250/1995 art. 6º-A (Lei 15.270/2025, DOU 27.11.2025, art. 8º effects from 1.1.2026;
official MJ copy https://dspace.mj.gov.br/bitstream/1/16356/1/LEI_PR_2025_15270.html,
SHA-256 ed5d15afd498bffcd68aabab88337209247858ff0fee8f81e2207ed703a60c5d):
caput: “por uma mesma pessoa jurídica a uma mesma pessoa física residente no Brasil em montante
superior a R$ 50.000,00 (cinquenta mil reais) em um mesmo mês fica sujeito à retenção na fonte
do Imposto sobre a Renda das Pessoas Físicas à alíquota de 10% (dez por cento) sobre o total”;
§ 1º: “São vedadas quaisquer deduções da base de cálculo”; § 2º recalculates multiple same-month
payments on their total; § 3º excludes lucros e dividendos meeting all three cumulative conditions:
I - “relativos a resultados apurados até o ano-calendário de 2025”;
II - “cuja distribuição tenha sido aprovada até 31 de dezembro de 2025”; e
III - “exigíveis nos termos da legislação civil ou empresarial, desde que seu pagamento, crédito,
emprego ou entrega ocorra nos termos originalmente previstos no ato de aprovação”.
2025 remains exempt under Lei 9.249/1995 art. 10 and Lei 15.270/2025 art. 8º. Whole-BRL amounts. -/
def dividendMonths (g : CanonGlobal) : List Json := arr (g.raw.getObjValD TaxKernel.K.«brDividendPayerMonths».name)

/-- Lei 9.250/1995 art. 6º-A § 3º II and art. 16-A § 1º XII (b) (Lei 15.270/2025, held MJ copy
br_lei15270_mj_20261127.html, SHA-256 ed5d15afd498bffcd68aabab88337209247858ff0fee8f81e2207ed703a60c5d),
as extended in force for 2026 by STF Medida Cautelar in ADIs 7912 and 7914 (26/12/2025, Min. Nunes Marques;
plenary referendum pending after destaque of 18/02/2026; held STF pages br_stf_adi7912_news1.txt SHA-256
c988841b57c2427d95e27b6c84c5b2a6199941b5d0cdfe0d8e78f7617d9fafc7 and br_stf_adi7912_portal.txt SHA-256
b472ddf3cf2402514e58ce6ad47843eca8097e2dc294dc288b09496fa7ddd07f: "prorrogou até 31 de janeiro de 2026 o
prazo relacionado à exigência de aprovação da distribuição de lucros e dividendos previsto na Lei 15.270/2025"):
when `distributionApprovedOn` (YYYY-MM-DD) is supplied, timely iff valid calendar date <= 2026-01-31;
when absent, falls back to `distributionApprovedBy2025`. -/
def priorDividendApprovedTimely (d : Json) : Bool :=
  let s := TaxKernel.K.«distributionApprovedOn».str d
  if s == "" then
    TaxKernel.K.«distributionApprovedBy2025».bool d
  else
    match s.splitOn "-" with
    | [ys, ms, ds] =>
      if ys.length == 4 && ms.length == 2 && ds.length == 2 then
        match ys.toNat?, ms.toNat?, ds.toNat? with
        | some y, some m, some day =>
          let leap := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
          let maxDay :=
            if m == 2 then (if leap then 29 else 28)
            else if m == 4 || m == 6 || m == 9 || m == 11 then 30
            else 31
          let validDate := y ≥ 1900 && m ≥ 1 && m ≤ 12 && day ≥ 1 && day ≤ maxDay
          validDate && (y ≤ 2025 || (y == 2026 && m == 1))
        | _, _, _ => false
      else false
    | _ => false

/-- Lei 9.250/1995 art. 6º-A § 3º I-III (with STF ADI 7912/7914 cautelar extending II to 2026-01-31): all three cumulative conditions proven on the payment. -/
def dividendPaymentPriorExempt (p : Json) : Bool :=
  let ry := TaxKernel.K.«resultYear».int p (-1)
  ry > 0 && ry ≤ 2025 && TaxKernel.K.«resultYearConfirmed».bool p &&
    priorDividendApprovedTimely p &&
    TaxKernel.K.«legallyEnforceableOriginalTerms».bool p

/-- A payment's art. 6º-A § 3º status is established if resultYear = 2026 (not pre-2026),
or resultYear <= 2025 with all three § 3º conditions proven, or resultYear <= 2025 with
priorProfitExceptionEvaluated confirmed (so missing § 3º conditions are known not to hold). -/
def dividendPaymentValid (month : String) (p : Json) : Bool :=
  let ry := TaxKernel.K.«resultYear».int p (-1)
  let priorOk := ry > 0 && ry ≤ 2025 &&
    (dividendPaymentPriorExempt p || TaxKernel.K.«priorProfitExceptionEvaluated».bool p)
  TaxKernel.K.«amount».int p > 0 && TaxKernel.K.«resultYearConfirmed».bool p && (ry == 2026 || priorOk) &&
    TaxKernel.K.«paymentDateConfirmed».bool p &&
    (TaxKernel.K.«date».str p).startsWith (month ++ "-") && (TaxKernel.K.«date».str p).length == 10 &&
    (["paid", "credited", "employed", "delivered"] : List String).contains (TaxKernel.K.«eventKind».str p)

def dividendMonthTotal (j : Json) : Int :=
  isum ((arr (j.getObjValD TaxKernel.K.«payments».name)).map fun p =>
    if dividendPaymentPriorExempt p then 0 else pos (TaxKernel.K.«amount».int p))

def dividendMonthValid (all : List Json) (j : Json) : Bool :=
  let month := TaxKernel.K.«month».str j
  let payer := TaxKernel.K.«payerId».str j
  let recipient := TaxKernel.K.«recipientId».str j
  let ps := arr (j.getObjValD TaxKernel.K.«payments».name)
  let validMonth := (["2026-01", "2026-02", "2026-03", "2026-04", "2026-05", "2026-06",
    "2026-07", "2026-08", "2026-09", "2026-10", "2026-11", "2026-12"] : List String).contains month
  let groupCount := (all.filter fun k =>
    TaxKernel.K.«month».str k == month && TaxKernel.K.«payerId».str k == payer &&
    TaxKernel.K.«recipientId».str k == recipient).length
  validMonth && payer != "" && recipient != "" && groupCount == 1 && !ps.isEmpty &&
    TaxKernel.K.«payerLegalEntityConfirmed».bool j && TaxKernel.K.«payerResidentInBrazil».bool j &&
    TaxKernel.K.«recipientIndividualConfirmed».bool j && TaxKernel.K.«recipientResidentInBrazil».bool j &&
    TaxKernel.K.«recipientIsHouseholdMemberConfirmed».bool j && TaxKernel.K.«allPaymentsIncluded».bool j &&
    ps.all (dividendPaymentValid month)

/-- Lei 9.250/1995 art. 6º-A (Lei 15.270/2025): R$ 50,000 a month (money unit) and 10 % (bp). -/
def dividendMonthLimit : Int := 50000
def dividendMonthBp : Int := 1000

def dividendMonthTax (total : Int) : Int :=
  if total ≤ dividendMonthLimit then 0 else bp total dividendMonthBp

def dividendMonthF : Family :=
  { name := "1100 IRRF resident dividends, complete payer-month (2026 optional input)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let groups := dividendMonths g
      groups.zipIdx.flatMap fun (j, i) =>
        let total := dividendMonthTotal j
        if !dividendMonthValid groups j || total ≤ dividendMonthLimit then [] else
        [charge .pit "IRRF, dividendos residentes, payer-month" total id (fun x => bp x dividendMonthBp)
          (event := s!"payer-month {i + 1}")
          (statute := "Lei 9.250/1995 art. 6º-A caput, §§ 1º-3º (Lei 15.270/2025): same payer and resident individual in one 2026 month above R$ 50,000; 10 % on the full taxable monthly sum, no deductions; art. 6º-A § 3º I-III historical-profit exception applied only where all three conditions are proven")] }

/-! ## Annual minimum income tax IRPFM and reducer (2026+, Lei 9.250/1995 arts. 13, 16-A, 16-B) -/

/- Lei 9.250/1995 arts. 13, 16-A and 16-B, inserted by Lei 15.270/2025 art. 2º (DOU 27.11.2025,
art. 8º effects from 1.1.2026; official MJ copy
https://dspace.mj.gov.br/bitstream/1/16356/1/LEI_PR_2025_15270.html,
SHA-256 ed5d15afd498bffcd68aabab88337209247858ff0fee8f81e2207ed703a60c5d):
- art. 16-A caput: "A partir do exercício de 2027, ano-calendário de 2026, a pessoa física cuja soma
  de todos os rendimentos recebidos no ano-calendário seja superior a R$ 600.000,00 (seiscentos mil
  reais) fica sujeita à tributação mínima do Imposto sobre a Renda das Pessoas Físicas".
- art. 16-A § 1º I-XII and § 7º: base includes rural activity result (Lei 8.023 arts. 4, 5, 14) and
  all annual incomes including exclusive/definitive and exempt/zero/reduced, excluding strictly
  items I-XII (including XII: pre-2026 profits approved until 31.12.2025 and paid/credited in
  2026-2028 on approved terms) and § 7º mandatory statutory notary/registry transfers.
- art. 16-A § 2º: I - REND >= R$ 1.200.000,00 -> 10%; II - R$ 600.000,00 < REND < R$ 1.200.000,00 ->
  linear Alíquota % = (REND / 60.000) - 10, so tax = REND * (REND - 600.000) / 6.000.000.
- art. 16-A § 3º I-V and § 4º: deduct DAA PIT (art. 12), exclusive IRRF on included income,
  Lei 14.754/2023 arts. 1-13 tax, other definitive IRPF on included income, and art. 16-B reducer;
  if negative, IRPFM due under §§ 3º-4º is 0.
- art. 16-A §§ 5º-6º and art. 13: deduct art. 6º-A advance withholding from the §§ 3º-4º amount;
  a negative balance is refundable in the annual adjustment return.
- art. 16-B §§ 1º-8º: reducer where (effCorp + effPf) exceeds the nominal IRPJ+CSLL cap (34%
  general, 40% insurance/capitalization and LC 105 art. 1º § 1º II-VII, IX-X, 45% banks LC 105
  art. 1º § 1º I), conditioned on § 4º corporate financial statements (or § 6º simplified profit
  for non-lucro-real entities); Prouni scholarships (§ 8º) count as corporate tax paid.
2025 remains on prior Lei 9.249/1995 art. 10 (no IRPFM). Whole-BRL amounts. -/

/-- Lei 9.250/1995 art. 16-A § 2º I-II: gross IRPFM before §§ 3º-5º credits and reducer (whole BRL). -/
def irpfmSchedule (rend : Int) : Int :=
  if rend ≤ 600000 then 0
  else if rend ≥ 1200000 then bp rend 1000
  else divR .down (rend * (rend - 600000)) 6000000

/-- Lei 9.250/1995 art. 16-A § 1º XII (a)-(c) (with STF ADI 7912/7914 cautelar extending (b) to 2026-01-31): prior-2025 dividend excluded only with all three conditions proven. -/
def irpfmDivPriorExempt (d : Json) : Bool :=
  let ry := TaxKernel.K.«resultYear».int d (-1)
  ry > 0 && ry ≤ 2025 && TaxKernel.K.«resultYearConfirmed».bool d &&
    priorDividendApprovedTimely d &&
    (TaxKernel.K.«paid2026To2028OriginalTerms».bool d || TaxKernel.K.«legallyEnforceableOriginalTerms».bool d)

def irpfmDivItemValid (d : Json) : Bool :=
  let ry := TaxKernel.K.«resultYear».int d (-1)
  let priorOk := ry > 0 && ry ≤ 2025 &&
    (irpfmDivPriorExempt d || TaxKernel.K.«priorProfitExceptionEvaluated».bool d)
  TaxKernel.K.«amount».int d > 0 && TaxKernel.K.«resultYearConfirmed».bool d && (ry == 2026 || priorOk)

def irpfmExclusions (j : Json) : Int :=
  pos (TaxKernel.K.«exclCapitalGainsNonExchange».int j) +
  pos (TaxKernel.K.«exclRraExclusive».int j) +
  pos (TaxKernel.K.«exclInheritanceGiftAdvance».int j) +
  pos (TaxKernel.K.«exclSavingsDeposit».int j) +
  pos (TaxKernel.K.«exclExemptSecuritiesV».int j) +
  pos (TaxKernel.K.«exclExemptAgroSecurities».int j) +
  pos (TaxKernel.K.«exclRuralExemptPortion».int j) +
  pos (TaxKernel.K.«exclIndemnities».int j) +
  pos (TaxKernel.K.«exclLei7713Art6XIVXXI».int j) +
  pos (TaxKernel.K.«exclOtherExemptSecuritiesNonEquity».int j) +
  pos (TaxKernel.K.«exclNotaryMandatoryTransfers».int j)

def irpfmAllDividendsGross (j : Json) : Int :=
  isum ((arr (j.getObjValD TaxKernel.K.«dividends».name)).map fun d => pos (TaxKernel.K.«amount».int d)) +
    pos (TaxKernel.K.«taxableDividends».int j)

def irpfmTaxableDividends (j : Json) : Int :=
  isum ((arr (j.getObjValD TaxKernel.K.«dividends».name)).map fun d =>
    if irpfmDivPriorExempt d then 0 else pos (TaxKernel.K.«amount».int d)) +
    pos (TaxKernel.K.«taxableDividends».int j)

def irpfmNonDivGross (j : Json) : Int :=
  if TaxKernel.K.«nonDividendGrossIncome».has j then pos (TaxKernel.K.«nonDividendGrossIncome».int j)
  else pos (pos (TaxKernel.K.«grossIncome».int j) - irpfmAllDividendsGross j)

def irpfmValid (j : Json) : Bool :=
  let ds := arr (j.getObjValD TaxKernel.K.«dividends».name)
  TaxKernel.K.«residentIndividualConfirmed».bool j &&
    TaxKernel.K.«allAnnualIncomeIncluded».bool j &&
    TaxKernel.K.«exclusionsEvaluated».bool j &&
    TaxKernel.K.«creditsEvaluated».bool j &&
    ds.all irpfmDivItemValid

/-- Lei 9.250/1995 art. 16-B § 1º I-III nominal IRPJ+CSLL cap percentage (34, 40, or 45). -/
def irpfmCapPct (cat : String) : Int :=
  match cat with
  | "bank" => 45
  | "insuranceOrOtherFinancial" => 40
  | _ => 34

/-- Lei 9.250/1995 art. 16-B §§ 3º III, 4º, 6º: accounting profit if financial statements (§ 4º)
or simplified non-lucro-real records (§ 6º) are supplied; otherwise 0 (no reducer granted). -/
def irpfmCorpProfit (d : Json) : Int :=
  if TaxKernel.K.«financialStatementsProvided».bool d then
    pos (TaxKernel.K.«corpAccountingProfit».int d)
  else if TaxKernel.K.«simplifiedProfitOpted».bool d && TaxKernel.K.«notLucroReal».bool d &&
      TaxKernel.K.«simplifiedRecordsConfirmed».bool d then
    pos (pos (TaxKernel.K.«revenue».int d) -
      pos (TaxKernel.K.«payrollAndCharges».int d) -
      pos (TaxKernel.K.«cogs».int d) -
      pos (TaxKernel.K.«rawMaterialsPackaging».int d) -
      pos (TaxKernel.K.«qualifyingRent».int d) -
      pos (TaxKernel.K.«qualifyingBankInterest».int d) -
      pos (TaxKernel.K.«industrialDepreciation».int d))
  else 0

/-- Lei 9.250/1995 art. 16-B §§ 1º-4º, 6º, 8º: per-payer reducer in whole BRL. -/
def irpfmItemReducer (totalTaxableDiv deltaIrpfm : Int) (d : Json) : Int :=
  if irpfmDivPriorExempt d || totalTaxableDiv ≤ 0 || deltaIrpfm ≤ 0 then 0 else
  let amt := pos (TaxKernel.K.«amount».int d)
  let corpProfit := irpfmCorpProfit d
  if amt ≤ 0 || corpProfit ≤ 0 then 0 else
  let corpTax := pos (TaxKernel.K.«corpIrpjCsllDue».int d) + pos (TaxKernel.K.«prouniScholarships».int d)
  let capNum := irpfmCapPct (TaxKernel.K.«payerCategory».str d "general")
  let num := 100 * corpTax * totalTaxableDiv + 100 * deltaIrpfm * corpProfit -
    capNum * corpProfit * totalTaxableDiv
  let den := 100 * corpProfit * totalTaxableDiv
  if num ≤ 0 then 0 else divR .down (amt * num) den

/-- Sum of art. 6º-A withholding across valid `brDividendPayerMonths` groups on the same input. -/
def irpfmSeriesAdvance6A (g : CanonGlobal) : Int :=
  let groups := dividendMonths g
  isum (groups.map fun j =>
    if dividendMonthValid groups j then dividendMonthTax (dividendMonthTotal j) else 0)

def irpfmF (pitOf : List String → HouseholdLine → Int) : Family :=
  { name := "1100 IRPFM annual minimum tax and art. 16-B reducer (2026 optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      if !TaxKernel.K.«brIrpfmAnnual».has g.raw then
        -- 2 Dec 2026: Lei 9.250/1995 art. 16-A caput, §§ 2º-3º (Lei 15.270/2025): a line that gives only the household's
        -- `dividends` and has one earning adult is assessed on the year's aggregate: REND = that adult's wages,
        -- self-employment and pension + rentalIncome + dividends (taken as paid out of results from 2026 on, so § 1º XII
        -- does not apply); less the tax of the annual return (§ 3º I); no art. 16-B reducer without the payer's
        -- statements (§ 4º). The art. 6º-A monthly withholding is an advance credited here (art. 16-A § 5º), so it does
        -- not change the year's total. Lines with interest or capital gains (exclusive taxation, § 1º I-II) are left out.
        let c := g.household
        let earners := c.adults.filter fun a => a.wages + a.selfEmployment + a.pension != 0
        if c.dividends ≤ 0 || earners.length > 1 || c.interest != 0 || c.capitalGains != 0 then [] else
        let rend := isum (c.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension) + pos c.rentalIncome + c.dividends
        let daa := pos (pitOf args c)
        let due := pos (irpfmSchedule rend - daa)
        if due == 0 then [] else
        [charge .pit "IRPFM, tributação anual de altas rendas (Lei 9.250 art. 16-A)" rend (fun _ => rend) (fun _ => due)
          (event := "year")
          (statute := s!"Lei 9.250/1995 art. 16-A caput, §§ 2º-3º (Lei 15.270/2025): REND R$ {rend}; minimum R$ {irpfmSchedule rend} less the annual return's tax R$ {daa} (§ 3º I); dividends taken as paid from results of 2026 on; no art. 16-B reducer (payer statements not given)")]
      else
      let j := g.raw.getObjValD TaxKernel.K.«brIrpfmAnnual».name
      if !irpfmValid j then [] else
      let nonDivGross := irpfmNonDivGross j
      let allDivGross := irpfmAllDividendsGross j
      let grossTotal := nonDivGross + allDivGross
      let nonDivBase := pos (nonDivGross - irpfmExclusions j)
      let taxableDiv := irpfmTaxableDividends j
      let rend := nonDivBase + taxableDiv
      let daaTax := if TaxKernel.K.«irpfDaaDue».has j then pos (TaxKernel.K.«irpfDaaDue».int j) else pos (pitOf args g.household)
      let preReducerCredits := daaTax +
        pos (TaxKernel.K.«irrfExclusiveOnIncluded».int j) +
        pos (TaxKernel.K.«lei14754Tax».int j) +
        pos (TaxKernel.K.«otherDefinitiveTaxOnIncluded».int j)
      let irpfmBeforeReducer := pos (irpfmSchedule rend - preReducerCredits)
      let irpfmWithoutDiv := pos (irpfmSchedule nonDivBase - preReducerCredits)
      let deltaIrpfm := pos (irpfmBeforeReducer - irpfmWithoutDiv)
      let totalReducer := isum ((arr (j.getObjValD TaxKernel.K.«dividends».name)).map (irpfmItemReducer taxableDiv deltaIrpfm))
      let dueBeforeAdvance := pos (irpfmSchedule rend - preReducerCredits - totalReducer)
      let advance6A := if TaxKernel.K.«art6AWithheld».has j then pos (TaxKernel.K.«art6AWithheld».int j) else irpfmSeriesAdvance6A g
      if dueBeforeAdvance == 0 && advance6A == 0 then [] else
      [charge .pit "IRPFM, tributação anual de altas rendas (Lei 9.250 art. 16-A)" grossTotal
        (fun _ => rend) (fun _ => dueBeforeAdvance) (credit := advance6A) (refundable := true)
        (event := "year")
        (statute := s!"Lei 9.250/1995 arts. 13, 16-A (caput, §§ 1º-7º) and 16-B (Lei 15.270/2025): base R$ {rend} after § 1º/§ 7º exclusions; pre-reducer credits R$ {preReducerCredits} (§ 3º I-IV); art. 16-B reducer R$ {totalReducer} (§ 3º V, conditioned on § 4º financial statements or § 6º simplified records); refundable art. 6º-A advance credit R$ {advance6A} (§§ 5º-6º)")] }

def families (pitOf : List String → HouseholdLine → Int) (y : Nat) (inssOf : Int → Int := BrTax.inssAnnual) : List Family :=
  [icmsF y, plrF pitOf y inssOf, itcmdF y, itbiContribF, presumidoF y, fundF, jurosF y, ruralInsuranceRecordF, BrGlobal.Social.contractorF, financialEmployerF, stockMonthF y] ++
    (if y ≥ 2026 then [dividendMonthF, irpfmF pitOf] else [])

def unsupported (g : CanonGlobal) : List String :=
  let presRejected :=
    if g.entity == .company && presumidoSelected g && !presumido g then
      if presumidoBarredArt14II g.company then
        ["lucroPresumido: barred by Lei 9.718/1998 art. 14 II (obligatory lucro real for asserted financial/capitalização class): lucro real applies"]
      else
        [s!"lucroPresumido: prior-year revenue or current-turnover proxy exceeds Lei 9.718/1998 art. 13 / art. 14 I limit (R$ {presumidoLimit (co g)} for asserted prior-year months): lucro real applies"]
    else []
  presRejected ++ (if !keyed g then [] else
  icmsUnsupported g ++ itcmdUnsupported g
  ++ when (g.entity != .company && (adultsJ g).any (fun a =>
      TaxKernel.K.«profitSharing».int a > 0 && (plrSplit a g.year).isNone))
    "PLR incomplete: amount/count aggregates do not identify which installments lose classification under Lei 10.101/2000 art. 2 §§ 8-9. Supply complete profitSharingInstallments matching the aggregate amount/count, with positive amount, month, assessment year and atLeastOneCalendarQuarterSincePrevious for the second payment. PLR IRRF and incremental employee/employer contributions are not computed for that adult; ordinary wages remain assessed."
  ++ when (presumido g) "lucro presumido: assessment-period months read from periodMonths/assessmentMonths (default 12, clamped 0..12), scaling the IRPJ adicional band (R$ 20,000/month, Lei 9.249/1995 art. 3 § 1) and the 2026 LC 224/2025 art. 4 § 5 I excess-revenue threshold (R$ 5,000,000/year prorated); revenue by activity read from presumidoActivity or businessActivity (default 8 % IRPJ / 12 % CSLL for regime election). Prior-year receipts are approximated by current turnover when priorYearRevenue is absent; prior-year months active (priorYearMonths) and Lei 9.718 art. 14 III-VII exclusions need separate facts"
  ++ when ((arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).any fun i => kindOf i == "fundIncome") "funds: come-cotas at 15 % (20 % short-term) on the year's income; the regressive complement at redemption (Lei 11.033 art. 1) not applied")

/-- A dividend income record does not by itself establish the payer-month and result-year
conditions for the 2026 withholding or the base and credits for the annual minimum tax. -/
def dividendRecordNotes (y : Nat) (g : CanonGlobal) : List String :=
  when (y ≥ 2026 &&
      (arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).any (fun i => kindOf i == "dividend"))
    "2026 standalone dividend income record: cannot be linked to a confirmed complete payer-month series; any withholding for this record and Lei 9.250 art. 16-A annual minimum/credit need separate facts"

def irpfmAnnualPresentValid (y : Nat) (g : CanonGlobal) : Bool :=
  y ≥ 2026 && g.entity != .company && TaxKernel.K.«brIrpfmAnnual».has g.raw &&
    irpfmValid (g.raw.getObjValD TaxKernel.K.«brIrpfmAnnual».name)

def dividendMonthNotes (y : Nat) (g : CanonGlobal) : List String :=
  let groups := dividendMonths g
  if y < 2026 || g.entity == .company || groups.isEmpty then [] else
  when (!irpfmAnnualPresentValid y g)
    "2026 resident dividend payer-month: annual minimum under Lei 9.250 art. 16-A and withholding credit not computed from this series" ++
    (groups.zipIdx.filterMap fun (j, i) =>
      if dividendMonthValid groups j then none else
      some s!"resident dividend payer-month {i + 1}: complete unique payer, resident individual, month, dated payments and post-2025 result facts not all confirmed; withholding not computed")

def irpfmNotes (y : Nat) (g : CanonGlobal) : List String :=
  if y < 2026 || g.entity == .company || !TaxKernel.K.«brIrpfmAnnual».has g.raw then [] else
  let j := g.raw.getObjValD TaxKernel.K.«brIrpfmAnnual».name
  if !irpfmValid j then
    ["2026 brIrpfmAnnual: resident status, complete annual income, § 1º exclusions, § 3º credits or dividend result-year facts not all confirmed; IRPFM not computed"]
  else
    (arr (j.getObjValD TaxKernel.K.«dividends».name)).zipIdx.filterMap fun (d, i) =>
      if TaxKernel.K.«reducerClaimed».bool d && !irpfmDivPriorExempt d && irpfmCorpProfit d ≤ 0 then
        some s!"2026 brIrpfmAnnual dividend {i + 1}: Lei 9.250 art. 16-B reducer not granted without § 4º corporate financial statements or § 6º simplified non-lucro-real profit records"
      else none

/-- RIR/2018 arts. 42 and 689; RFB IRPF2026 Q207/Q077 (2026-04-23):
"Os rendimentos produzidos pelo imóvel, fruto de locação, devem ser declarados em nome
 do(s) proprietário(s) ou usufrutuário(s)"; each spouse includes "o total dos rendimentos
 próprios e 50% dos rendimentos produzidos pelos bens comuns". The ownership rule is
unchanged in 2025/2026; `declOf` and `inssOf` select that year's existing calculation.
Official PDF: https://www.gov.br/receitafederal/pt-br/centrais-de-conteudo/publicacoes/perguntas-e-respostas/dirpf/p-r-irpf-2026-v1-00-2026-04-23.pdf
SHA-256 f3740385c07fa4dc52f8614d009dd5bd038fbeb8bd935f89da4e9bc26ed2a3b0. -/
def annualWithRentShares (declOf : Int → Int → Nat → Int × Bool)
    (inssOf : Int → Int) (c : HouseholdLine) (rent0 rent1 : Int) : Int :=
  let a0 := c.adult1
  let tax0 := fun n => (declOf (BrTax.taxable a0 rent0) (inssOf a0.wages) n).1
  match c.adult2? with
  | none => BrTax.toReais (tax0 c.nChildren)
  | some a1 =>
    let tax1 := fun n => (declOf (BrTax.taxable a1 rent1) (inssOf a1.wages) n).1
    BrTax.toReais (min (tax0 c.nChildren + tax1 0) (tax0 0 + tax1 c.nChildren))

/-- Explicit domestic `incomes[].person` identifies the rental owner. Unattributed legacy
household rent retains its common-property convention; other capital categories are unchanged. -/
def rentalOwnerFamily (pitOf : List String → HouseholdLine → Int)
    (declOf : Int → Int → Nat → Int × Bool) (inssOf : Int → Int) (f : Family) : Family :=
  if (f.id != some AmerCommon.capitalStackId) then f else
  { f with run := fun args g previous =>
      if g.entity == .company || g.household.adults.length > 2 then f.run args g previous else
      let raw := arr (g.raw.getObjValD TaxKernel.K.«incomes».name)
      let owned := g.incomes.zipIdx.filterMap fun (inc, i) =>
        if inc.kind != .rent || inc.foreign then none else
        match (raw.getD i Json.null).getObjVal? TaxKernel.K.«person».name with
        | .ok v => match v.getNat? with
          | .ok n => if n < g.household.adults.length && n < 2 && n == inc.person
              then some (n, inc.amount) else none
          | .error _ => none
        | .error _ => none
      if owned.isEmpty then f.run args g previous else
      let addition := routedAdd g
      let c := addToRaw g.household addition
      let couple := c.adult2?.isSome
      let shared := c.rentalIncome - isum (owned.map (·.2))
      let r0 := (if couple then half1 shared else shared) +
        isum ((owned.filter (fun x => x.1 == 0)).map (·.2))
      let r1 := half2 shared + isum ((owned.filter (fun x => x.1 == 1)).map (·.2))
      let pooled0 := if couple then half1 c.rentalIncome else c.rentalIncome
      let delta := annualWithRentShares declOf inssOf c r0 r1 -
        annualWithRentShares declOf inssOf c pooled0 (half2 c.rentalIncome)
      if delta == 0 then f.run args g previous else
      let amount := addition.capitalGains + addition.interest + addition.dividends + addition.rentalIncome
      let tax := stackedTax (pitOf args) g.household addition + delta
      [charge .pit "Income tax on additional capital income and gains (1.x model, stacked)" amount id
        (fun _ => tax) (event := "capital income")
        (statute := "RIR/2018 arts. 42, 689; RFB IRPF2026 Q207/Q077: explicit rental ownership; Lei 9.250 arts. 8, 10 and 11-A, year-specific annual assessment")] }

def wrapModel (pitOf : List String → HouseholdLine → Int) (y : Nat) (m : GlobalModel)
    (inssOf : Int → Int := BrTax.inssAnnual)
    (declOf : Int → Int → Nat → Int × Bool := BrTax.decl) : GlobalModel :=
  { m with families := m.families.map (fun f => wrapFam y (rentalOwnerFamily pitOf declOf inssOf f)) ++ families pitOf y inssOf,
           unsupported := fun a g => m.unsupported a g ++ unsupported g ++ dividendRecordNotes y g ++ dividendMonthNotes y g ++ irpfmNotes y g ++ jurosUnsupported y g ++ financialEmployerUnsupported g ++ stockMonthUnsupported y g }

/-! ## Checks -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard interstateBp "SP" "BA" false == 700
#guard interstateBp "GO" "SP" false == 1200
#guard interstateBp "ES" "SP" true == 400
#guard benefitValid 1 2026 && benefitValid 3 2032 && !benefitValid 5 2025
-- PLR R$ 20,000 (from May 2025): 27.5 % x 20,000 - 3,166.80 = 2,333.20
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard plrTax true 20000 == 2333
#guard plrTax false 20000 == 2376
#guard presumedBase 2025 1000000 3200 false == 320000
#guard presumedBase 2026 6000000 3200 false == 1920000 + 32000
-- Lei 9.249/1995 arts. 3, 15, 20 & LC 224/2025 art. 4 §§ 4 VII, 5 (2026 excess-revenue uplift)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard presumedPct "retail" == (800, 1200) && presumedPct "domesticTrade" == (800, 1200)
#guard presumedBase 2026 5597600 800 false == 452588 && presumedBase 2026 5597600 3200 false == 1810355
-- LC 224/2025 art. 4 § 5 I (2026 proportional threshold: R$ 2.5M / 6m, R$ 1.25M / 3m; 2025 no uplift)
#guard presumedBase 2026 2798800 800 false 6 == 226294 && presumedBase 2026 2500000 800 false 6 == 200000
#guard presumedBase 2026 1399400 800 false 3 == 113147 && presumedBase 2026 1250000 800 false 3 == 100000
#guard presumedBase 2025 2798800 800 false 6 == 223904
#guard itcmdBase (Json.mkObj [("value", toJson (1000000 : Int)), ("assetKind", "unlistedShares"), ("bookValue", toJson (200000 : Int))]) == 200000
#guard ufesp 2025 == 3702 && ufesp 2026 == 3842
-- Lei 11.033/2004 art. 3º III, § 1º I-III (FII exemption boundaries, 2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("listed", toJson true)])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (99 : Int)), ("listed", toJson true)])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("listed", toJson false)])
#guard fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("quotaholderShareBp", toJson (999 : Int))])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("quotaholderShareBp", toJson (1000 : Int))])
#guard fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("quotaholderIncomeShareBp", toJson (1000 : Int))])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("quotaholderIncomeShareBp", toJson (1001 : Int))])
#guard fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("relatedHoldingBp", toJson (2999 : Int))])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("relatedHoldingBp", toJson (3000 : Int))])
#guard fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("relatedIncomeShareBp", toJson (3000 : Int))])
#guard !fiiExempt (Json.mkObj [("quotaholders", toJson (100 : Int)), ("relatedIncomeShareBp", toJson (3001 : Int))])
-- Lei 9.250/1995 art. 6º-A boundaries: R$ 50,000 exempt; R$ 50,001 -> 10 % on full sum (R$ 5,000); § 3º I-III exempt only with all 3 conditions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dividendMonthTax 50000 == 0 && dividendMonthTax 50001 == 5000
#guard dividendPaymentPriorExempt (Json.mkObj [("amount", toJson (80000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson true), ("legallyEnforceableOriginalTerms", toJson true)]) == true
#guard dividendPaymentPriorExempt (Json.mkObj [("amount", toJson (80000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson true), ("legallyEnforceableOriginalTerms", toJson false)]) == false
-- Lei 9.250/1995 art. 16-A § 2º boundaries: <= 600k -> 0; 600,001 -> 0 (0.10 BRL floor); 606k -> 606; 900k -> 45,000 (5 %); 1.2M -> 120,000 (10 %); 1.5M -> 150,000 (10 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard irpfmSchedule 600000 == 0 && irpfmSchedule 600001 == 0 && irpfmSchedule 606000 == 606
#guard irpfmSchedule 900000 == 45000 && irpfmSchedule 1200000 == 120000 && irpfmSchedule 1500000 == 150000
-- Lei 9.250/1995 art. 16-A § 1º XII historical-profit exclusion: all 3 conditions required
#guard irpfmDivPriorExempt (Json.mkObj [("amount", toJson (700000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson true), ("paid2026To2028OriginalTerms", toJson true)]) == true
#guard irpfmDivPriorExempt (Json.mkObj [("amount", toJson (700000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson false), ("paid2026To2028OriginalTerms", toJson true)]) == false
#guard irpfmDivPriorExempt (Json.mkObj [("amount", toJson (1500000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson false), ("distributionApprovedOn", "2026-01-20"), ("paid2026To2028OriginalTerms", toJson true)]) == true
#guard irpfmDivPriorExempt (Json.mkObj [("amount", toJson (1500000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson false), ("distributionApprovedOn", "2026-01-31"), ("paid2026To2028OriginalTerms", toJson true)]) == true
#guard irpfmDivPriorExempt (Json.mkObj [("amount", toJson (1500000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson false), ("distributionApprovedOn", "2026-02-01"), ("paid2026To2028OriginalTerms", toJson true)]) == false
#guard dividendPaymentPriorExempt (Json.mkObj [("amount", toJson (80000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson false), ("distributionApprovedOn", "2026-01-31"), ("legallyEnforceableOriginalTerms", toJson true)]) == true
#guard dividendPaymentPriorExempt (Json.mkObj [("amount", toJson (80000 : Int)), ("resultYear", toJson (2025 : Int)), ("resultYearConfirmed", toJson true), ("distributionApprovedBy2025", toJson true), ("distributionApprovedOn", "2026-02-01"), ("legallyEnforceableOriginalTerms", toJson true)]) == false
-- Lei 9.250/1995 art. 16-B reducer: 34 % general cap (full & partial), § 4º financial-statement gate, 45 % bank cap, § 6º simplified profit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard irpfmItemReducer 1200000 120000 (Json.mkObj [("amount", toJson (1200000 : Int)), ("resultYear", toJson (2026 : Int)), ("resultYearConfirmed", toJson true), ("payerCategory", "general"), ("financialStatementsProvided", toJson true), ("corpIrpjCsllDue", toJson (680000 : Int)), ("corpAccountingProfit", toJson (2000000 : Int))]) == 120000
#guard irpfmItemReducer 1200000 120000 (Json.mkObj [("amount", toJson (1200000 : Int)), ("resultYear", toJson (2026 : Int)), ("resultYearConfirmed", toJson true), ("payerCategory", "general"), ("financialStatementsProvided", toJson true), ("corpIrpjCsllDue", toJson (560000 : Int)), ("corpAccountingProfit", toJson (2000000 : Int))]) == 48000
#guard irpfmItemReducer 1200000 120000 (Json.mkObj [("amount", toJson (1200000 : Int)), ("resultYear", toJson (2026 : Int)), ("resultYearConfirmed", toJson true), ("payerCategory", "general"), ("financialStatementsProvided", toJson false), ("corpIrpjCsllDue", toJson (680000 : Int)), ("corpAccountingProfit", toJson (2000000 : Int))]) == 0
#guard irpfmItemReducer 1200000 120000 (Json.mkObj [("amount", toJson (1200000 : Int)), ("resultYear", toJson (2026 : Int)), ("resultYearConfirmed", toJson true), ("payerCategory", "bank"), ("financialStatementsProvided", toJson true), ("corpIrpjCsllDue", toJson (800000 : Int)), ("corpAccountingProfit", toJson (2000000 : Int))]) == 60000
#guard irpfmItemReducer 1200000 120000 (Json.mkObj [("amount", toJson (1200000 : Int)), ("resultYear", toJson (2026 : Int)), ("resultYearConfirmed", toJson true), ("payerCategory", "general"), ("simplifiedProfitOpted", toJson true), ("notLucroReal", toJson true), ("simplifiedRecordsConfirmed", toJson true), ("revenue", toJson (3000000 : Int)), ("payrollAndCharges", toJson (1000000 : Int)), ("corpIrpjCsllDue", toJson (560000 : Int))]) == 48000

-- Lei 9.718/1998 art. 14 I-II (2025 & 2026): R$ 78M / 12-month proportional limit & bank/finance/capitalização bar
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard presumidoLimit (Json.mkObj []) == 78000000 && presumidoLimit (Json.mkObj [("priorYearMonths", toJson (6 : Int))]) == 39000000
#guard presumidoBarredArt14II ({ flags := ["csllLc105I"] } : Company) == true
#guard presumidoBarredArt14II ({ flags := ["csllArt3IIC"] } : Company) == true
#guard presumidoBarredArt14II ({ flags := [] } : Company) == false
-- Lei 7.689/1988 art. 3º I, II-B "a", III & LC 224/2025 arts. 7º, 14 I "b" (2025 & 2026 lucro presumido CSLL rates)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard presumidoCsllBp 2025 false ({ flags := [] } : Company) == 900
#guard presumidoCsllBp 2025 false ({ flags := ["csllArt3I"] } : Company) == 1500
#guard presumidoCsllBp 2025 false ({ flags := ["csllArt3IIB"] } : Company) == 900
#guard presumidoCsllBp 2026 false ({ flags := ["csllArt3IIB"] } : Company) == 900
#guard presumidoCsllBp 2026 true ({ flags := ["csllArt3IIB"] } : Company) == 1200
#guard presumidoCsllBp 2026 true ({ flags := ["csllArt3I"] } : Company) == 1500
#guard presumidoCsllBp 2026 true ({ flags := [] } : Company) == 900
-- LC 224/2025 art. 14 I "a" (CSLL +10 % presumed-margin uplift effective 1 Apr 2026: 0 in Q1 2026, 9/12 annual 2026, full in Q2-Q4 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard presumedBase 2026 2000000 1200 true 3 1 false == 240000
#guard presumedBase 2026 2000000 1200 true 3 1 true == 249000
#guard presumedBase 2026 6000000 1200 true 12 1 true == 729000
#guard presumedBase 2026 2000000 800 false 3 1 false == 166000
#guard presumedBase 2025 2000000 1200 true 3 1 true == 240000

end BrGlobal.Cover



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : BrGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : BrGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : BrGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end

-- B6 statute tests: begin (reais; expected values by arithmetic from the anchored rate (BrGlobal/Anchors.lean) and the quoted statutes; not the model's output)
/- Lei 9.249/1995 art. 9 § 2 as amended by LC 224/2025 art. 8 (from 2026): juros sobre capital próprio withheld at 17,5 %;
   Lei 11.033/2004 art. 1: fixed income 22,5 % to 180 days, 20 % to 360. JCP 100 000 received by an individual in 2026:
   17 500; the rate the line reads: 1 750 bp; a 200-day fixed-income term: 2 000 bp. -/
-- provenance: statute (Lei 9.249/1995 art. 9 § 2 (LC 224/2025 art. 8), via anchor anchor_BrGlobal_Cover_jcpBp; Lei 11.033/2004 art. 1 II)
#guard (BrGlobal.Cover.jurosRate 2026 (Lean.Json.mkObj [("class", "jcp"), ("payer", "company")])).map (·.1) == some 1750
#guard (BrGlobal.Cover.jurosRate 2026 (Lean.Json.mkObj [("class", "fixedIncome"), ("termDays", 200)])).map (·.1) == some 2000
#guard ((BrGlobal.Cover.jurosF 2026).run [] { id := "b", year := 2026, household := default, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", "interest"), ("class", "jcp"), ("payer", "company"), ("amount", 100000)]])] } []).map (·.due) == [17500]
-- B6 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): Lei 9.250/1995 art. 6º-A caput (Lei 15.270/2025; law/l9250_planalto_20261211.txt): one
payer's dividends to one resident individual "em montante superior a R$ 50.000,00 ... em um mesmo mês" bear 10 % on the
whole sum: 50.000 -> nothing; 50.001 -> 5.000 (5.000,10, the real dropped); 100.000 -> 10.000. -/
-- provenance: statute (Lei 9.250/1995 art. 6º-A (Lei 15.270/2025), law/l9250_planalto_20261211.txt)
#guard BrGlobal.Cover.dividendMonthTax 50000 == 0 && BrGlobal.Cover.dividendMonthTax 50001 == 5000 && BrGlobal.Cover.dividendMonthTax 100000 == 10000
-- B8 statute tests: end
