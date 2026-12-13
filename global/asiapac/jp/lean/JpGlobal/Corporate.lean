import JpGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import JpGlobal.FamilyIds

/-!
# Japan 2025: corporation tax, local corporation tax, withholding on non-residents (1200)

Sources: e-Gov API v2, asof 2025-07-01 (`jp/law/egov/hojinzei_2025-07-01.*`, `chihohojinzei_…`, `shotokuzei_…`, `fukko_…`).
* **法人税法 art. 66 (1)**: ordinary corporations "百分の二十三・二の税率"; **(2)**: capital ≤ 1億円, the first 8 m yen of
  income "百分の十九"; **租特 art. 42-3-2**: that 19 % read as 15 % for years beginning by 2027-03-31 (flag `sme`).
* **地方法人税法 art. 10 (1)**: "課税標準法人税額に百分の十・三の税率" (10.3 % of the corporation tax).
* **所得税法 arts. 212 (1), 213 (1) 1**: 20 % on domestic-source income paid to non-residents and foreign corporations;
  **復興財源確保法 art. 28**: special reconstruction income tax 2.1 % of that tax (to 2037): 20.42 %.
## FT review (2026-11-21, third pass): truncation of the base and of the tax
e-Gov API v2, 国税通則法 (昭和37年法律第66号) asof 2025-07-01 (`jp/law/egov/tsusokuho_2025-07-01.*`):
* **art. 118 (1)**: "国税（印紙税及び附帯税を除く。…）の課税標準 … を計算する場合において、その額に千円未満の端数があるとき、
  又はその全額が千円未満であるときは、その端数金額又はその全額を切り捨てる" (the base to 1,000 yen);
* **art. 119 (1)**: "国税（自動車重量税、印紙税及び附帯税を除く。…）の確定金額に百円未満の端数があるとき、又はその全額が百円未満
  であるときは、その端数金額又はその全額を切り捨てる" (the tax to 100 yen).
法人税 (base: 所得の金額) and 地方法人税 (base: 課税標準法人税額, art. 9 of its act) are both 国税 under these articles.
The withholding charges keep 1-yen amounts (art. 119 (2) with 施行令 art. 40: not changed here).
-/

namespace JpGlobal.Corporate
open TaxKernel TaxKernel.Global

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 2042, statute := "所得税法 213 (1) 1 (20 %) + 復興財源確保法 28 (2.1 % of it)" },
      { kind := .royalty, rateBp := 2042, statute := "所得税法 161 (1) 11, 213 (1) 1 + 復興 28" },
      { kind := .services, rateBp := 2042, statute := "所得税法 161 (1) 6, 213 (1) 1 + 復興 28" },
      { kind := .interest, rateBp := 2042, statute := "所得税法 161 (1) 10 (loan interest), 213 (1) 1 (20 %) + 復興財源確保法 28 (2.1 % of it)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def documentedTreatyRule (year : Int) (raw : Lean.Json) (payment : Payment) : Option WhtRule :=
  let facts := raw.getObjValD TaxKernel.K.«treatyFacts».name
  let stated := fun (key : String) => (facts.getObjValAs? Bool key).toOption
  let shareBp := fun (key : String) => match facts.getObjValD key with
    | .num _ => (facts.getObjValAs? Nat key).toOption.filter (· ≤ 10000)
    | _ => none
  let recipientCompany := (raw.getObjValAs? Bool "toCompany").toOption
  let state := TaxKernel.K.«recipientState».str raw
  if (raw.getObjValAs? Bool "treaty").toOption != some true || recipientCompany.isNone ||
      stated "jpReliefAtSourceConfirmed" != some true then none
  else if state == "BR" && payment.kind == .interest then
    -- Japan–Brazil art. 10(2),(3),(5),(7), 1976 Protocol art. 2: the PE exclusion names paragraphs (1) and (2), not (3).
    if stated "specialRelationshipExcess" != some false then none else
    match TaxKernel.K.«treatyClass».str facts with
    | "brazilWhollyOwnedPublicAgency" =>
      if recipientCompany == some true then
        some (WhtRule.zero .interest "Japan–Brazil art. 10(3): interest paid to a qualifying wholly owned incorporated public agency or instrumentality")
      else none
    | "ordinaryInterest" =>
      if stated "sourceEstablishmentConnected" == some false then
        some { kind := .interest, rateBp := 1250, statute := "Japan–Brazil art. 10(2), 1976 Protocol art. 2: other eligible interest, 12.5% source ceiling" }
      else none
    | _ => none
  else if stated "sourceEstablishmentConnected" == some true then none
  else if state == "SK" && payment.kind == .royalty then
    -- Japan–Czechoslovakia art. 12(1)-(6): resident recipient, arm's-length royalties not attributable to a Japanese PE.
    if stated "sourceEstablishmentConnected" != some false || stated "specialRelationshipExcess" != some false ||
        stated "principalPurpose" == some true then none else
    match TaxKernel.K.«treatyClass».str facts with
    | "industrial" | "patentRoyalty" => some { kind := .royalty, rateBp := 1000, statute := "Japan–Czechoslovakia art. 12(2)(a),(3)(a): industrial royalties, 10% source ceiling" }
    | "cultural" | "copyrightRoyalty" => some (WhtRule.zero .royalty "Japan–Czechoslovakia art. 12(2)(b),(3)(b): cultural royalties exempt in the source state")
    | _ => none
  else if stated "beneficialOwner" != some true then none
  else match state, payment.kind with
  | "CL", .interest =>
    -- Japan–Chile art. 11(2)–(4),(6),(8), Protocol 6: the temporary ordinary rate ended in 2018.
    if stated "sourceEstablishmentConnected" != some false || stated "sourceFixedBaseConnected" != some false ||
        stated "specialRelationshipExcess" != some false || stated "principalPurpose" != some false then none else
    match TaxKernel.K.«chileArticle11LenderClass».str facts with
    | "other" => some { kind := .interest, rateBp := 1000, statute := "Japan–Chile art. 11(2)(b): ordinary eligible interest, 10% source ceiling" }
    | "bank" | "insurer" | "qualifyingIndependentFinance" | "equipmentSellerCredit" | "qualifyingFundedEnterprise" =>
      match stated "chileArticle11EquivalentLoanArrangement" with
      | some false => some { kind := .interest, rateBp := 400, statute := "Japan–Chile art. 11(2)(a)(i)–(v): qualifying lender or seller credit, 4% source ceiling" }
      | some true => some { kind := .interest, rateBp := 1000, statute := "Japan–Chile art. 11(4), Protocol 6: qualifying interest under the specified loan arrangement, 10% source ceiling" }
      | none => none
    | _ => none
  | "AM", .interest =>
    -- Japan–USSR art. 8 through 2025; Japan–Armenia arts. 11, 29(2),(5) from 1 January 2026.
    if stated "sourceEstablishmentConnected" != some false || stated "specialRelationshipExcess" != some false then none else
    match year with
    | 2025 => match stated "armenianArticle8PublicInterest" with
      | some true => some (WhtRule.zero .interest "Japan–USSR art. 8(3),(4): confirmed qualifying public recipient or publicly supported debt")
      | some false => some { kind := .interest, rateBp := 1000, statute := "Japan–USSR art. 8(2): other eligible interest, 10% source ceiling" }
      | none => none
    | 2026 =>
      if stated "principalPurpose" != some false then none else
      match stated "armenianArticle11PublicInterest" with
      | some true => some (WhtRule.zero .interest "Japan–Armenia art. 11(3): confirmed qualifying public beneficial owner or publicly supported debt")
      | some false => some { kind := .interest, rateBp := 500, statute := "Japan–Armenia art. 11(2): other eligible interest, 5% source ceiling" }
      | none => none
    | _ => none
  | "CH", .interest | "DK", .interest | "ES", .interest =>
    -- Japan–Switzerland, Japan–Denmark and Japan–Spain art. 11(1),(2): residence-only and specified contingent interest.
    if stated "sourceEstablishmentConnected" != some false || stated "specialRelationshipExcess" != some false ||
        stated "principalPurpose" != some false || (state == "CH" &&
          (stated "sourceFixedBaseConnected" != some false || stated "swissArticle11InterposedDebt" != some false)) then none else
    let convention := if state == "CH" then "Japan–Switzerland" else if state == "DK" then "Japan–Denmark" else "Japan–Spain"
    match TaxKernel.K.«treatyClass».str facts with
    | "ordinaryInterest" =>
      if stated "article11ResidenceOnlyEntitlementConfirmed" == some true then
        some (WhtRule.zero .interest (convention ++ " art. 11(1): eligible interest taxable only in the beneficial owner's residence state"))
      else none
    | "contingentInterest" => some { kind := .interest, rateBp := 1000, statute := convention ++ " art. 11(2): specified contingent or similar interest, 10% source ceiling" }
    | _ => none
  | "IL", .dividend | "KR", .dividend =>
    -- Japan–Israel and Japan–Korea arts. 10(2)–(4): voting ownership throughout six months before the accounting period ends.
    if stated "sourceEstablishmentConnected" != some false || stated "sourceFixedBaseConnected" != some false ||
        stated "principalPurpose" != some false then none else
    let convention := if state == "IL" then "Japan–Israel" else "Japan–Korea"
    let votes := shareBp "sixMonthMinimumVotingSharesBeforePeriodEndBp"
    if recipientCompany == some false || votes.any (· < 2500) then
      some { kind := .dividend, rateBp := 1500, statute := convention ++ " art. 10(2)(b): other eligible dividends, 15% source ceiling" }
    else if votes.any (· ≥ 2500) then
      some { kind := .dividend, rateBp := 500, statute := convention ++ " art. 10(2)(a): corporate owner of at least 25% of voting shares throughout the prescribed six months, 5% source ceiling" }
    else none
  | "PH", .dividend =>
    -- Japan–Philippines art. 10(2),(5), 2006 Protocol III: either direct share test throughout six months before payment.
    if stated "sourceEstablishmentConnected" != some false || stated "sourceFixedBaseConnected" != some false then none else
    let votes := shareBp "sixMonthMinimumDirectVotingSharesBeforePaymentBp"
    let shares := shareBp "sixMonthMinimumDirectIssuedSharesBeforePaymentBp"
    if recipientCompany == some false || (votes.any (· < 1000) && shares.any (· < 1000)) then
      some { kind := .dividend, rateBp := 1500, statute := "Japan–Philippines art. 10(2)(b): other qualifying dividends, 15% source ceiling" }
    else if votes.any (· ≥ 1000) || shares.any (· ≥ 1000) then
      some { kind := .dividend, rateBp := 1000, statute := "Japan–Philippines art. 10(2)(a): company directly holding at least 10% of voting or issued shares throughout the six months before payment, 10% source ceiling" }
    else none
  | "PH", .royalty =>
    -- Japan–Philippines art. 12(2),(4)–(7), 2006 Protocol V: select the ceiling by the licensed right.
    if stated "sourceEstablishmentConnected" != some false || stated "sourceFixedBaseConnected" != some false ||
        stated "specialRelationshipExcess" != some false then none else
    match TaxKernel.K.«treatyClass».str facts with
    | "filmRoyalty" | "radioTelevisionFilmOrTape" => some { kind := .royalty, rateBp := 1500, statute := "Japan–Philippines art. 12(2)(a): cinematograph films and films or tapes for radio or television broadcasting, 15% source ceiling" }
    | "otherArticle12Royalty" => some { kind := .royalty, rateBp := 1000, statute := "Japan–Philippines art. 12(2)(b),(4): other qualifying royalties, 10% source ceiling" }
    | _ => none
  | "AE", .dividend =>
    -- Japan–UAE art. 10(2),(4), Protocol 4: the six-month minimum includes direct and indirect voting shares.
    if stated "sourceEstablishmentConnected" != some false || stated "principalPurpose" != some false then none else
    let ordinary : WhtRule := { kind := .dividend, rateBp := 1000, statute := "Japan–UAE art. 10(2)(b), Protocol 4: eligible dividend outside the lower tier, 10% source ceiling" }
    if recipientCompany == some false || stated "payerDividendDeductible" == some true then some ordinary else
    match shareBp "sixMonthMinimumDirectOrIndirectVotingSharesBp" with
    | some votes => if votes < 1000 then some ordinary else if stated "payerDividendDeductible" == some false then
        some { kind := .dividend, rateBp := 500, statute := "Japan–UAE art. 10(2)(a): corporate beneficial owner of at least 10% of voting shares for the six months ending on entitlement, 5% ceiling" }
      else none
    | none => none
  | "AU", .dividend =>
    -- Japan–Australia art. 10(2)–(4),(8), notes para. 3: determine the deductible-payer override before the exemption and ordinary tiers.
    if stated "sourceEstablishmentConnected" != some false || stated "principalPurpose" != some false then none else
    match stated "payerDividendDeductible" with
    | none => none
    | some true => (stated "moreThanHalfAssetsJapaneseRealProperty").map fun above =>
        { kind := .dividend, rateBp := if above then 1500 else 1000,
          statute := if above then "Japan–Australia art. 10(4)(a): deductible distribution, over half the payer's assets in Japanese real property, 15% ceiling"
            else "Japan–Australia art. 10(4)(b): other deductible distribution, 10% ceiling" }
    | some false =>
      let ordinary : WhtRule := { kind := .dividend, rateBp := 1000, statute := "Japan–Australia art. 10(2)(b): other eligible dividends, 10% source ceiling" }
      if recipientCompany == some false then some ordinary else
      let minimum := shareBp "twelveMonthMinimumDirectVotingPowerAtEntitlementBp"
      let className := TaxKernel.K.«australiaArticle10Para3Qualification».str facts
      if minimum.any (· ≥ 8000) && ["article23ListedCompany", "fiveOrFewerQualifyingCompanies", "competentAuthorityGrant"].contains className then
        some (WhtRule.zero .dividend "Japan–Australia art. 10(3)(a)–(c), art. 23: eligible company with at least 80% direct voting power for the twelve months ending on entitlement")
      else if minimum.any (· < 8000) || className == "none" then
        (shareBp "directVotingPowerBp").map fun votes => if votes < 1000 then ordinary else
          { kind := .dividend, rateBp := 500, statute := "Japan–Australia art. 10(2)(a): company directly owning at least 10% of the payer's voting power, 5% ceiling" }
      else none
  | "TH", .dividend =>
    -- Japan–Thailand art. 10(2)–(4), Protocol 4: both ceilings require the six months before the accounting period ends.
    let votes := (facts.getObjValAs? Nat "sixMonthMinimumVotingSharesBeforePeriodEndBp").toOption
    if recipientCompany != some true || stated "sourceEstablishmentConnected" != some false ||
        stated "principalPurpose" != some false || !votes.any (fun share => 2500 ≤ share && share ≤ 10000) then none else
    match stated "payerIndustrialUndertakingUnderArticle10" with
    | some true => some { kind := .dividend, rateBp := 1500, statute := "Japan–Thailand art. 10(2)(a),(3)(b),(4), Protocol 4: qualifying company dividend from an industrial undertaking, 15% source ceiling" }
    | some false => some { kind := .dividend, rateBp := 2000, statute := "Japan–Thailand art. 10(2)(b),(4): qualifying company dividend from another payer, 20% source ceiling" }
    | none => none
  | "QA", .dividend =>
    -- Japan–Qatar art. 10(2),(4),(6), Protocol 5: measure votes or issued shares throughout the six months ending on entitlement.
    if stated "sourceEstablishmentConnected" != some false || stated "sourceFixedBaseConnected" != some false ||
        stated "qatarWhollyGovernmentOwnedInstitution" != some false || stated "principalPurpose" == some true then none else
    let qualifies := fun (key : String) => match facts.getObjValD key with
      | .num _ => (facts.getObjValAs? Nat key).toOption.bind fun ratio =>
        if ratio ≤ 10000 then some (decide (1000 ≤ ratio)) else none
      | _ => none
    let votes := qualifies "sixMonthMinimumVotingPowerBp"
    let shares := qualifies "sixMonthMinimumIssuedSharesBp"
    let deductible := stated "payerDividendDeductible"
    if recipientCompany == some false || deductible == some true || (votes == some false && shares == some false) then
      some { kind := .dividend, rateBp := 1000, statute := "Japan–Qatar art. 10(2)(b),(4): ordinary eligible dividend, 10% source ceiling" }
    else if deductible == some false && (votes == some true || shares == some true) then
      some { kind := .dividend, rateBp := 500, statute := "Japan–Qatar art. 10(2)(a): eligible corporate owner of at least 10% of votes or issued shares for six months, 5% source ceiling" }
    else none
  | "LV", .dividend =>
    -- Japan–Latvia arts. 10(2),(3),(5),(7), 22: the corporate exemption is not a stake threshold.
    let deductible := stated "payerDividendDeductible"
    let exempt := stated "article22ExemptionEntitled"
    if recipientCompany == some true && deductible == some false && exempt == some true then
      some (WhtRule.zero .dividend "Japan–Latvia arts. 10(3),(5),(7),22: eligible non-individual beneficial owner, no dividend deduction for the payer")
    else if recipientCompany == some false || deductible == some true || exempt == some false then
      some { kind := .dividend, rateBp := 1000, statute := "Japan–Latvia art. 10(2),(5),(7): eligible beneficial owner's ordinary dividend, 10% source ceiling" }
    else none
  | "HU", .royalty =>
    -- Japan–Hungary art. 12(2)–(6): distinguish the licensed right and leave any related-party excess unassessed.
    if stated "specialRelationshipExcess" == some true then none else
    match TaxKernel.K.«treatyClass».str facts with
    | "industrial" => some { kind := .royalty, rateBp := 1000, statute := "Japan–Hungary art. 12(2)(a),(3)(a),(4)-(6): eligible industrial royalty, 10% source ceiling" }
    | "cultural" => some (WhtRule.zero .royalty "Japan–Hungary art. 12(2)(b),(3)(b),(4)-(6): eligible cultural royalty exempt in the source state")
    | _ => none
  | "UA", .royalty =>
    -- Japan–USSR art. 9(2) through 2025; Japan–Ukraine arts. 12(2)-(6), 27, 28(2),(4) from 2026.
    if stated "sourceEstablishmentConnected" != some false || stated "specialRelationshipExcess" != some false ||
        stated "principalPurpose" == some true then none else
    match year, TaxKernel.K.«treatyClass».str facts with
    | 2025, "copyrightRoyalty" => some (WhtRule.zero .royalty "Japan–USSR art. 9(2)(a): qualifying copyright royalties exempt in the source state")
    | 2025, "patentRoyalty" => some { kind := .royalty, rateBp := 1000, statute := "Japan–USSR art. 9(2)(b): patent royalties, 10% source ceiling" }
    | 2026, "copyrightRoyalty" | 2026, "patentRoyalty" =>
      some { kind := .royalty, rateBp := 500, statute := "Japan–Ukraine arts. 12(2),(3), 28(2),(4): qualifying copyright or patent royalties, 5% source ceiling" }
    | _, _ => none
  | _, _ => none

def paymentWithholding (g : CanonGlobal) : List Charge :=
  let rawPayments := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.paymentsAbroad.zipIdx.map fun (payment, idx) =>
    let raw := rawPayments[idx]?.getD Lean.Json.null
    let assessed := TaxKernel.K.«jpSriLankaAssessedPayment».str raw
    let applicable := (g.year == 2025 || g.year == 2026) && TaxKernel.K.«recipientState».str raw == "LK" &&
      (raw.getObjValAs? Bool "treaty").toOption == some true &&
      (raw.getObjValAs? Bool "toCompany").toOption == some true
    -- Japan–Ceylon Convention VI(2),(4), VII(1),(3): assessed treaty claim at payment, no attributable PE.
    let rules : List WhtRule := if !applicable then [] else
      match payment.kind, assessed with
      | .dividend, "ordinaryTaxableCompanyDividend" =>
        [{ kind := .dividend, toCompany := some true, rateBp := 2000,
           statute := "Japan–Ceylon Convention VI(2),(4): Japan-resident company dividend to Sri Lankan company; ordinary domestic rate above the 20% treaty ceiling" }]
      | .interest, "residentBankInterest" =>
        [WhtRule.zero .interest "Japan–Ceylon Convention VII(1),(3): interest received by a resident banking institution, not attributable to a Japanese PE" (some true)]
      | _, _ => []
    let documented := if g.year == 2025 || g.year == 2026 then (documentedTreatyRule g.year raw payment).toList else []
    ({ wht with rules := documented ++ rules ++ wht.rules } : Wht).chargeOf payment idx

def cit : CorpRegime := { name := "法人税 (corporation tax)", sched := Schedule.flat 2320 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide
/-- OWN3 2026-11-29. 法人税法57条1項ただし書 (e-Gov, asof 2025-07-01 and 2026-04-01, revision 20260401_508AC0000000012):
「当該欠損金額に相当する金額が損金算入限度額（…当該各事業年度の所得の金額の百分の五十に相当する金額をいう。）…を超える場合は、
その超える部分の金額については、この限りでない。」 57条11項1号: for 中小法人等 (イ 普通法人 with 「資本金の額若しくは出資金の額が一億円以下
であるもの（第六十六条第五項第二号又は第三号…に掲げる法人に該当するもの及び…大通算法人を除く。）」) the limit reads 「所得の金額」.
The size test is the one `citOf` already uses (`sme` without `nationalSmallExcluded`); 57条11項2号・3号 (更生・再生, the first seven
years after establishment) need facts the line does not carry and are listed in `unsupported`. Both year keys. -/
def citLarge : CorpRegime := { cit with lossFull := 0, lossExcessBp := 5000 }

-- provenance: property (well-formedness of the parameter record)
theorem citLarge_valid : TaxKernel.Global.CorpRegime.wf citLarge = true := by decide
def citSme : CorpRegime := { name := "法人税 (中小法人)", sched := Schedule.ofList [(0, 1500), (8000000, 2320)] }

-- provenance: property (well-formedness of the parameter record)
theorem citSme_valid : TaxKernel.Global.CorpRegime.wf citSme = true := by decide
/-- 法人税法66(4), 租特42-3-2(3): prorate the reduced band for a short business year. -/
def corporateMonths (co : Company) : Int :=
  (co.flags.findSome? fun f => if f.startsWith "corporatePeriodMonths:" then
    (f.drop 22).toString.toInt? else none).getD 12

def citOf (co : Company) : CorpRegime :=
  if !co.flags.contains "sme" || co.flags.contains "nationalSmallExcluded" then citLarge else
  let rate := if co.flags.contains "reducedRateIneligible" then 1900
    else if co.flags.contains "reducedRateHighIncome" then 1700 else 1500
  { citSme with sched := Schedule.ofList [(0, rate), (8000000 * corporateMonths co / 12, 2320)] }

def citStatute : String := "法人税法 (昭和40年法律第34号) art. 66 (1)-(2) (e-Gov revision 20250620, asof 2025-07-01); 租税特別措置法 art. 42-3-2 (15 % on the first 8 m yen, years beginning by 2027-03-31)"
/-- 国税通則法 art. 118 (1): a national tax's base is truncated to 1,000 yen; art. 119 (1): the tax to 100 yen. -/
def base1000 (x : Int) : Int := (Rule.downTo 1000).apply x
def citTaxJ (co : Company) : Int := (citOf co).sched.tax (Rule.downTo 100) (base1000 ((citOf co).taxableProfit co))
def citChargeJ (co : Company) : Charge :=
  charge .cit (citOf co).name ((citOf co).beforeLosses co) (fun _ => base1000 ((citOf co).taxableProfit co)) (fun _ => citTaxJ co)
    (statute := citStatute ++ "; 国税通則法 art. 118 (1) (base: 1,000 円未満切捨て), 119 (1) (tax: 100 円未満切捨て)")
/-- 地方法人税法 art. 10 (1): 10.3 % of the corporation tax (base and tax truncated, 国税通則法 118 (1), 119 (1)). -/
def localCorp (co : Company) : Charge :=
  let n := citTaxJ co
  charge .cit "地方法人税 (local corporation tax)" n base1000 (fun x => (Rule.downTo 100).apply (divR .down (1030 * x) BP)) (statute := "地方法人税法 art. 10 (1) (asof 2025-07-01); 国税通則法 art. 118 (1), 119 (1)")


/-!
## 事業税 (enterprise tax) and 特別法人事業税 (special local corporate business tax)

地方税法第72条の24の7第1項第3号 (ordinary corporations, not 外形標準課税):
* income ≤ 4M yen: 3.5 %
* income > 4M to ≤ 8M yen: 5.3 %
* income > 8M yen: 7.0 %

特別法人事業税 (特別法人事業税及び特別法人事業譲与税に関する法律 art. 7 (3)): 37 % of enterprise tax.
地方税法第20条の4の2: base truncated to 1,000 yen, tax to 100 yen.
-/

/-- Enterprise tax schedule: 地方税法第72条の24の7第1項第3号. -/
def jigyozeiSched : Schedule := Schedule.ofList [(0, 350), (4000000, 530), (8000000, 700)]

-- provenance: property (well-formedness of the parameter record)
theorem jigyozeiSched_valid : TaxKernel.Schedule.wf jigyozeiSched = true := by decide

/-- f29 correction (2026-11-26): the three-step schedule is 地方税法 72条の24の7 第1項第3号 ("その他の法人") only.
72条の2 第1項第1号: イ "ロに掲げる法人以外の法人 付加価値割額、資本割額及び所得割額の合算額"; ロ ... "資本金の額若しくは出資金の額が
一億円以下のもの ... 所得割額". 72条の24の7 第1項第1号 (the イ companies): "イ 各事業年度の付加価値額に百分の一・二 ... ロ 各事業年度の
資本金等の額に百分の〇・五 ... ハ 各事業年度の所得に百分の一の標準税率". 特別法人事業税法 7条: 第1号 (the size-based companies)
"基準法人所得割額に百分の二百六十", 第3号 (other companies) "百分の三十七". Official text: e-Gov API,
laws.e-gov.go.jp/api/1/articles;lawId=325AC0000000226 (arts. 72条の2, 72条の24の7) and lawId=431AC0000000004 (art. 7),
fetched 2026-11-26 (current text; the held 2025-07-01 copy has the article without its sub-items and tables).
The size test uses the line's `sme` flag, as the corporation tax of this file does (法人税法 66 (2): capital of 1億円 or
less). A company without the flag is under the size-based regime: income levy 1.0 %, special tax 260 % of it; its
value-added levy (1.2 %) and capital levy (0.5 %) need amounts the line does not carry and are not charged. -/
def sizeBased (co : Company) : Bool := !co.flags.contains "sme"

-- Local Tax Act supplementary art. 8-3-3 (business years beginning from 1 April 2025): a corporation with stated capital
-- of 1億円 or less that was size-based in the preceding business year and whose paid-in capital (払込資本の額) exceeds
-- 十億円 stays size-based: inputs `company.priorYearSizeBased`, `company.paidInCapital`. Art. 72-2 (1) (i) (ロ) (1)-(2)
-- (business years beginning from 1 April 2026): a corporation wholly controlled by a 特定法人 (paid-in capital over
-- 五十億円) and itself with paid-in capital over 二億円 is size-based: `company.whollyOwnedBySpecifiedCorporation`.
-- Act No. 4 of 2024 supplementary art. 8 (2): for a business year beginning from 1 April 2026 to 31 March 2027 a
-- corporation newly caught by (ロ) (1)-(2) deducts two thirds of the excess of its size-based enterprise tax over the
-- income-only enterprise tax (hundred-yen fractions rounded up), see gaikeiCharges. The certified restructuring
-- carve-out of supplementary art. 8-3-4 is not tested.
/-- Local Tax Act 72-2(1)(1)(ro), current e-Gov text fetched 2026-11-26:
資本金の額若しくは出資金の額が一億円以下 or 資本若しくは出資を有しない.
An explicit capital amount at year end takes precedence over the size flag.
An absent amount is not zero capital: the existing flag is the supplied classification.
Without either fact the residual size-based category remains an input convention,
not a statutory presumption of capital above JPY100m; report that uncertainty. -/
def reducedCapitalRule (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  TaxKernel.K.«priorYearSizeBased».bool j && TaxKernel.K.«paidInCapital».int j > 1000000000

def whollyOwnedRule (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  decide (2026 ≤ g.year) && TaxKernel.K.«whollyOwnedBySpecifiedCorporation».bool j && TaxKernel.K.«paidInCapital».int j > 200000000

def enterpriseFacts (g : CanonGlobal) : Company :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let cap := TaxKernel.K.«capital».int j (TaxKernel.K.«paidUpCapital».int j (-1))
  let small0 := if cap < 0 then g.company.flags.contains "sme" else cap ≤ 100000000
  let small := small0 && !reducedCapitalRule g && !whollyOwnedRule g
  { g.company with flags := (g.company.flags.filter (· != "sme")) ++ (if small then ["sme"] else []) }


/-- Enterprise tax (事業税), income levy: 3.5 / 5.3 / 7 % (capital up to 1億円) or 1.0 % (size-based regime). -/
def jigyozei (co : Company) : Int :=
  let b := base1000 ((citOf co).taxableProfit co)
  if sizeBased co then (Rule.downTo 100).apply (divR .down (100 * b) BP) else jigyozeiSched.tax (Rule.downTo 100) b

/-- 特別法人事業税: 37 % of the income levy (法律 art. 7 第3号), 260 % for size-based companies (第1号). -/
def tokubetsuJigyozei (co : Company) : Int :=
  (Rule.downTo 100).apply (divR .down ((if sizeBased co then 26000 else 3700) * jigyozei co) BP)

def jigyozeiCharge (co : Company) : Charge :=
  charge .cit "事業税 (enterprise tax)" ((citOf co).beforeLosses co) (fun _ => base1000 ((citOf co).taxableProfit co)) (fun _ => jigyozei co)
    (level := .local) (statute := if sizeBased co then "地方税法第72条の2第1項第1号イ, 第72条の24の7第1項第1号ハ (所得割 1 %; 付加価値割 1.2 % and 資本割 0.5 % are separate lines); 地方税法第20条の4の2 (rounding)" else "地方税法第72条の24の7第1項第3号 (3.5 %/5.3 %/7 %); 地方税法第20条の4の2 (rounding)")

def tokubetsuJigyozeiCharge (co : Company) : Charge :=
  charge .cit "特別法人事業税 (special local corporate business tax)" (jigyozei co) id (fun _ => tokubetsuJigyozei co)
    (level := .local) (statute := if sizeBased co then "特別法人事業税及び特別法人事業譲与税に関する法律 art. 7 第1号 (260 % of the income levy, size-based companies)" else "特別法人事業税及び特別法人事業譲与税に関する法律 art. 7 第3号 (37 % of enterprise tax)")

/-- clf2 (2026-12-01): 付加価値割 and 資本割 of the size-based regime (地方税法 72条の2 第1項第1号イ), both year keys.
Official text: e-Gov API laws.e-gov.go.jp/api/1/articles;lawId=325AC0000000226, articles 72_14, 72_15, 72_20, 72_21,
72_24_7, fetched 2026-12-01 (current text, in force in 2026). 72条の24の7 第1項第1号: "イ 付加価値額に百分の一・二"
and "ロ 資本金等の額に百分の〇・五". 72条の14: "付加価値額は、各事業年度の報酬給与額、純支払利子及び純支払賃借料の合計額
（第七十二条の二十において「収益配分額」という。）と各事業年度の単年度損益との合計額による". 72条の20: where 報酬給与額
exceeds "百分の七十" of 収益配分額, "雇用安定控除額は、当該事業年度の報酬給与額から当該事業年度の収益配分額に百分の七十の
割合を乗じて得た金額を控除した金額". 72条の21 第1項 (資本金等の額: 法人税法2条16号 amount at year end, with adjustments)
and the table for "千億円を超える法人" (above 1000億円: 50 %, above 5000億円: 25 %, capped at 一兆円).
Inputs (company): `payroll` (報酬給与額), `netInterestPaid` (純支払利子, default 0), `netRentPaid` (純支払賃借料, default 0),
`shihonkintou` (資本金等の額; absent: `capital`, then `paidUpCapital`). 単年度損益 = the income before losses carried
forward (72条の18). Conditions: size-based company (modelled); 72条の15 inclusion of pension contributions, 72条の19
(派遣) adjustments, 72条の22 (exempt/foreign business split) and 72条の21 第1項 第1-3号 adjustments: not modelled
(input `shihonkintou` carries the adjusted amount). Absent payroll/interest/rent and capital: no line (as before). -/
def jpPos (x : Int) : Int := if x < 0 then 0 else x

def fukaKachiBase (g : CanonGlobal) (co : Company) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let pay := jpPos (TaxKernel.K.«payroll».int j 0)
  let rev := pay + jpPos (TaxKernel.K.«netInterestPaid».int j 0) + jpPos (TaxKernel.K.«netRentPaid».int j 0)
  let va := rev + (citOf co).beforeLosses co
  let koyo := if 10 * pay > 7 * rev then pay - (7 * rev) / 10 else 0
  base1000 (jpPos (va - koyo))

def fukaKachiInputs (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  -- reviewer 2026-12-01: an input that is present counts, zero included (an explicit payroll of 0 makes the base the
  -- year’s 単年度損益 alone, 72条の14); absent inputs still write no line.
  TaxKernel.K.«payroll».int j (-1) ≥ 0 || TaxKernel.K.«netInterestPaid».int j (-1) ≥ 0 || TaxKernel.K.«netRentPaid».int j (-1) ≥ 0

def fukaKachiWari (g : CanonGlobal) (co : Company) : Int :=
  (Rule.downTo 100).apply (divR .down (120 * fukaKachiBase g co) BP)

def shihonkintou (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  jpPos (TaxKernel.K.«shihonkintou».int j (TaxKernel.K.«capital».int j (TaxKernel.K.«paidUpCapital».int j 0)))

/-- 72条の21 table: up to 1000億円 in full, 1000億-5000億 at 50 %, 5000億-1兆 at 25 %, nothing above 1兆. -/
def shihonWariBase (g : CanonGlobal) : Int :=
  let c := shihonkintou g
  let a := 100000000000
  let b := 500000000000
  let t := 1000000000000
  let p1 := if c < a then c else a
  let p2 := if c ≤ a then 0 else ((if c < b then c else b) - a) / 2
  let p3 := if c ≤ b then 0 else ((if c < t then c else t) - b) / 4
  base1000 (p1 + p2 + p3)

def shihonWari (g : CanonGlobal) : Int :=
  (Rule.downTo 100).apply (divR .down (50 * shihonWariBase g) BP)

def gaikeiCharges (g : CanonGlobal) (co : Company) : List Charge :=
  if !sizeBased co then [] else
  (if fukaKachiInputs g then
    [charge .cit "事業税 付加価値割 (enterprise tax, value-added levy)" (fukaKachiBase g co) id (fun _ => fukaKachiWari g co)
      (level := .local) (statute := "地方税法第72条の24の7第1項第1号イ (1.2 %), 第72条の14, 第72条の20 (雇用安定控除); 第20条の4の2")]
   else [])
  ++ (if shihonkintou g > 0 then
    [charge .cit "事業税 資本割 (enterprise tax, capital levy)" (shihonWariBase g) id (fun _ => shihonWari g)
      (level := .local) (statute := "地方税法第72条の24の7第1項第1号ロ (0.5 %), 第72条の21; 第20条の4の2")]
   else [])
  ++ (if !(whollyOwnedRule g && !reducedCapitalRule g && g.year == 2026) then [] else
    let incomeOnly := jigyozeiSched.tax (Rule.downTo 100) (base1000 ((citOf co).taxableProfit co))
    let sizeTax := jigyozei co + (if fukaKachiInputs g then fukaKachiWari g co else 0) + (if shihonkintou g > 0 then shihonWari g else 0)
    let excess := sizeTax - incomeOnly
    if excess ≤ 0 then [] else
    let relief := ((2 * excess + 2) / 3 + 99) / 100 * 100
    [flatCharge .cit "事業税 経過措置 (transitional deduction for newly size-based subsidiaries)" (0 - relief) (base := excess)
      (level := .local) (statute := "地方税法等の一部を改正する法律 (令和6年法律第4号) 附則第8条第2項: two thirds of the excess of the size-based enterprise tax over the income-only enterprise tax, business years beginning 1 April 2026 to 31 March 2027")])

/-- Corporate inhabitants income levies at the statutory standard local rates.
Local Tax Act 51 (prefecture: 1 %) and 314-4 (municipality: 6 %);
20-4-2 (base to 1,000 yen and each levy to 100 yen), read for both2025 and2026. -/
def inhabitantsCharge (co : Company) (rate : Int) (name statute : String) : Charge :=
  charge .cit name (citTaxJ co) base1000
    (fun x => (Rule.downTo 100).apply (divR .down (rate * x) BP))
    (level := .local) (statute := statute ++ "; 地方税法第20条の4の2 (base to 1,000 yen; levy to 100 yen)")

def prefecturalInhabitants (co : Company) : Charge :=
  inhabitantsCharge co 100 "道府県民税 (corporate inhabitants income levy)"
    "地方税法第24条第1項第3号, 第51条 (statutory standard rate: 1 % of corporation tax)"

def municipalInhabitants (co : Company) : Charge :=
  inhabitantsCharge co 600 "市町村民税 (corporate inhabitants income levy)"
    "地方税法第294条第1項第3号, 第314条の4 (statutory standard rate: 6 % of corporation tax)"

/-!
Eligibility, both year keys: official 法人税法66(2),(5), 租特42-3-2 and
NTA No.5759 (令和8年4月1日現在法令等); fetched texts/hashes in XK1/sources.
"資本金の額若しくは出資金の額が一億円以下" (JPY100m);
"年八百万円以下" (JPY8m); "百分の十五 ... 年十億円を超える ... 百分の十七".
66(5)(2): "大法人 ... 完全支配関係"; large parent: "五億円以上" (JPY500m).
The sme/small flags, small=true or smallCorporationConditionsMet=true certify the
ordinary-company eligibility including all66(5) exclusions, the42-3-2 group
exclusion and the42-4(19)(8) adjusted reference-income classification. Capital alone
does not establish those conditions. Explicit contrary facts override certification.
noShareCapital certifies only the statutory no-capital category. largeParentControlled represents
66(5)(2)-(3), including multiple large parents. reducedRateIneligible represents
the preceding-three-year average income test (>JPY1.5bn; 租特42-4(19)(8)).
National exclusions do not by themselves change the separate enterprise-tax size
classification. Group aggregation and sector-specific rates remain outside this
ordinary-company rule (groupConsolidated/nationalSmallExcluded).
-/
/-- 租特42-3-2(1): "平成二十四年四月一日から令和九年三月三十一日".
NTA5759 [令和8年4月1日現在法令等], start-year table: "令7.4.1以後";
"所得の金額が年10億円を超える事業年度については、17％".
The explicit ISO start date overrides the usual April-start convention of a year key.
租特42-4(19)(8): "各基準年度の月数の合計数で除し、これに十二を乗じて";
"十五億円を超える法人". Reference annual income is the statutory adjusted amount,
not an unadjusted arithmetic average; new companies/reorganisations/group cases
must supply the adjusted amount or reducedRateIneligible certification.
-/
def businessYearStart (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  match j.getObjVal? TaxKernel.K.«businessYearStart».name with
  | .error _ => TaxKernel.K.«year».int g.raw 2025 * 10000 + 401
  | .ok _ =>
    let xs := (TaxKernel.K.«businessYearStart».str j).splitOn "-"
    let y := ((xs[0]?).getD "").toNat?.getD 0
    let m := ((xs[1]?).getD "").toNat?.getD 0
    let d := ((xs[2]?).getD "").toNat?.getD 0
    let days := if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
      else if [4,6,9,11].contains m then 30 else 31
    if xs.length != 3 || m < 1 || m > 12 || d < 1 || d > days then 0
    else Int.ofNat (y * 10000 + m * 100 + d)

def corporationFacts (g : CanonGlobal) : Company :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let attested := g.company.flags.contains "sme" || g.company.flags.contains "small" || TaxKernel.K.«small».bool j
    || TaxKernel.K.«smallCorporationConditionsMet».bool j
  let cap := TaxKernel.K.«paidUpCapital».int j (TaxKernel.K.«capital».int j (-1))
  let small := attested && ((cap ≥ 0 && cap ≤ 100000000) || cap < 0)
  let flags := (g.company.flags.filter (fun f => f != "sme" && f != "reducedRateHighIncome")) ++ (if small then ["sme"] else [])
  let excluded := TaxKernel.K.«largeParentControlled».bool j || TaxKernel.K.«largeParentExcluded».bool j
    || (TaxKernel.K.«parentCapital».int j ≥ 500000000 && TaxKernel.K.«parentOwnershipBp».int j ≥ 10000)
    || TaxKernel.K.«nationalSmallExcluded».bool j || TaxKernel.K.«groupConsolidated».bool j
  let months := min 12 (max 1 (TaxKernel.K.«accountingPeriodMonths».int j 12))
  let start := businessYearStart g
  let flags := flags ++ (if excluded then ["nationalSmallExcluded"] else [])
    ++ (if TaxKernel.K.«reducedRateIneligible».bool j || TaxKernel.K.«reducedRateReferenceAnnualIncome».int j (-1) > 1500000000
      || start < 20120401 || start > 20270331 then ["reducedRateIneligible"] else [])
    ++ (if start ≥ 20250401 && (cit.taxableProfit g.company) > 1000000000 * months / 12 then ["reducedRateHighIncome"] else [])
  { g.company with flags := flags ++ [s!"corporatePeriodMonths:{months}"] }

/-- The start of the business year for the measures below: the stated `businessYearStart`, else 1 April of the
year key. -/
def measureStart (g : CanonGlobal) : Int :=
  if ((g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«businessYearStart».name).isOk then businessYearStart g
  else if decide (2026 ≤ g.year) then 20260401 else 20250401

/-- The art. 59-3 deduction is taken by the shared company layer (`qualifyingIpIncome`, `nexusBp`); nothing more here. -/
def ipBoxDeduction (_g : CanonGlobal) : Int := 0

def afterIpBox (g : CanonGlobal) (co : Company) : Company := { co with profit := co.profit - ipBoxDeduction g }

/-- 租税特別措置法 art. 42-4 (1), (4), (19), business years beginning 1 April 2026 to 31 March 2027. Credit base:
the research costs, those entrusted to another person and carried out abroad counted at 70 %. Rate by the rate of
increase r of the research costs over the comparison amount (the average of the three years before): above 12 %,
11.5 % + (r − 12 %) × 0.375; from 0 to 12 %, 8.5 % + r × 0.25; below 0, 8.5 % − (−r) × 8.5/30, not below 0; 8.5 %
when there is no comparison amount; raised by min(10 %, (s − 10 %) × 0.5) of itself where research costs exceed
10 % of average sales (s); at most 14 %. Small and medium companies: 12 % (+ (r − 12 %) × 0.375), at most 17 %. Cap:
25 % of the corporation tax, moved by ±min(5 %, (|r| − 4 %) × 0.625) when r is beyond ±4 %, or raised by
min(10 %, (s − 10 %) × 2); small and medium: + 10 % when r is above 12 %. Rates in millionths, cut to 0.1 %.
Inputs: `company.rdSpend`, `rdEntrustedAbroad`, `rdComparison` (when absent the rate of increase is taken as nil,
8.5 % or 12 %), `averageSales` (when absent no intensity uplift). -/
def rdCredit (g : CanonGlobal) (corpTax : Int) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let rd := jpPos (TaxKernel.K.«rdSpend».int j)
  let start := measureStart g
  if rd == 0 || start < 20260401 || start > 20270331 then 0 else
  let abroad := min rd (jpPos (TaxKernel.K.«rdEntrustedAbroad».int j))
  let base := rd - divR .up (3 * abroad) 10
  let cmp := TaxKernel.K.«rdComparison».int j (-1)
  let hasCmp := cmp > 0
  let r : Int := if hasCmp then (rd - cmp) * 1000000 / cmp else 0
  let sales := TaxKernel.K.«averageSales».int j 0
  let s : Int := if sales > 0 then rd * 1000000 / sales else 0
  let sme := (corporationFacts g).flags.contains "sme"
  let cut := fun (x : Int) => x / 1000 * 1000
  let p0 : Int :=
    if sme then (if r > 120000 then 120000 + (r - 120000) * 375 / 1000 else 120000)
    else if !hasCmp then 85000
    else if r > 120000 then 115000 + (r - 120000) * 375 / 1000
    else if r >= 0 then 85000 + r / 4
    else jpPos (85000 - (-r) * 85 / 300)
  let up := if s > 100000 then min 100000 ((s - 100000) / 2) else 0
  let p := min (if sme then 170000 else 140000) (cut (p0 * (1000000 + up) / 1000000))
  let capS := if s > 100000 then min 100000 (cut ((s - 100000) * 2)) else 0
  let capR : Int :=
    if sme then (if r > 120000 then 100000 else 0)
    else if r > 40000 then min 50000 (cut ((r - 40000) * 625 / 1000))
    else if r < -40000 && s <= 100000 then - (min 50000 (cut ((-r - 40000) * 625 / 1000)))
    else 0
  let capBp := 250000 + (if capS > capR then capS else capR)
  min (base * p / 1000000) (corpTax * capBp / 1000000)

/-- 租税特別措置法 art. 42-12-5 as amended by Act No. 12 of 2026, business years beginning from 1 April 2026.
Para. 1, specified corporation (2,000 or fewer regular employees, and 10,000 or fewer with the companies it
controls): where the pay of continuing employees rose by 4 % or more, a credit of 10 % of the increase in total
pay (15 % from 5 %, 25 % from 6 %; + 5 % with the stated certification); larger companies have no credit. Small
and medium companies (para. 2): total pay up 1.5 % or more, 15 %; 2.5 % or more, 30 %. At most 20 % of the
corporation tax. A company with capital of 1,000,000,000 yen or more and 1,000 or more employees needs the
published declaration (`multiStakeholderPublished`). Inputs: `company.regularEmployees` (else `employees`),
`controlledCompaniesEmployees`, `continuingPay`, `continuingPayPrior`, `totalPay`, `totalPayPrior` (each total
falls back on the continuing figures), `wageCreditCertified`. -/
def wageCredit (g : CanonGlobal) (corpTax : Int) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let start := measureStart g
  let cont := TaxKernel.K.«continuingPay».int j 0
  let contPrior := TaxKernel.K.«continuingPayPrior».int j 0
  let tot := TaxKernel.K.«totalPay».int j cont
  let totPrior := TaxKernel.K.«totalPayPrior».int j contPrior
  if start < 20260401 || totPrior <= 0 || tot <= totPrior then 0 else
  let sme := (corporationFacts g).flags.contains "sme"
  let cert : Int := if TaxKernel.K.«wageCreditCertified».bool j then 500 else 0
  let emp := TaxKernel.K.«regularEmployees».int j (TaxKernel.K.«employees».int j (-1))
  let cap := TaxKernel.K.«paidUpCapital».int j (TaxKernel.K.«capital».int j 0)
  let rate : Int :=
    if sme then
      (if tot * 1000 >= totPrior * 1025 then 3000 + cert else if tot * 1000 >= totPrior * 1015 then 1500 + cert else 0)
    else if start > 20270331 || emp < 0 || emp > 2000 || emp + jpPos (TaxKernel.K.«controlledCompaniesEmployees».int j) > 10000 then 0
    else if cap >= 1000000000 && emp >= 1000 && !TaxKernel.K.«multiStakeholderPublished».bool j then 0
    else if contPrior <= 0 then 0
    else if cont * 100 >= contPrior * 106 then 2500 + cert
    else if cont * 100 >= contPrior * 105 then 1500 + cert
    else if cont * 100 >= contPrior * 104 then 1000 + cert
    else 0
  min (divR .down (rate * (tot - totPrior)) BP) (corpTax / 5)

def specialCredits (g : CanonGlobal) : Int :=
  let t := citTaxJ (afterIpBox g g.company)
  min t (rdCredit g t + wageCredit g t)

def citChargeSpecial (g : CanonGlobal) : Charge :=
  let co := afterIpBox g g.company
  let credits := specialCredits g
  if ipBoxDeduction g == 0 && credits == 0 then citChargeJ g.company else
  charge .cit (citOf co).name ((citOf co).beforeLosses g.company) (fun _ => base1000 ((citOf co).taxableProfit co)) (fun _ => citTaxJ co - credits)
    (statute := citStatute ++ "; 租税特別措置法 art. 42-4 (research credit), art. 42-12-5 (wage-increase credit): the credits reduce the corporation tax only")

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some JpGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let g0 := g
       let g := { g with company := afterIpBox g0 g0.company }
       let enterpriseCo := enterpriseFacts g
       paymentWithholding g
       ++ [citChargeJ g.company, localCorp g.company, jigyozeiCharge enterpriseCo, tokubetsuJigyozeiCharge enterpriseCo, prefecturalInhabitants g.company, municipalInhabitants g.company] ++ gaikeiCharges g enterpriseCo }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.lossesForward > 0 && (citOf (corporationFacts g)).lossFull == 0 then ["1200 法人税法57条: brought-forward losses limited to 50 % of income (57条1項ただし書); the full deduction of 57条11項2号・3号 (更生・再生, first seven years after establishment) is not assessed: the line carries no such facts"] else []) ++
  (if sizeBased (enterpriseFacts g) then ["事業税 (enterprise tax): capital above 1億円 is supplied, or no capital/SME classification is supplied and the residual 外形標準課税 category is used as an input convention (the statute supplies no default for missing capital): income levy 1.0 % and 特別法人事業税 260 % charged; the value-added levy (1.2 %) and capital levy (0.5 %) are not charged (no 付加価値額 / 資本金等の額 on the line): lower bound. The extensions of 72条の2第1項第1号ロ(1)-(2) (subsidiaries of companies with paid-in capital over 50億円) and 附則8条の3の3 are not tested"] else ["事業税 (enterprise tax): standard rates (地方税法第72条の24の7第1項第3号); excess rates of a prefecture and the light-rate condition of 第5項 (three or more prefectures, capital of 1,000万円 or more: flat 7 %) not modelled"])
  ++ ["Corporate inhabitants tax uses the statutory standard prefectural 1 % and municipal 6 % corporation-tax income levies. Local ordinance excess rates, office apportionment and per-capita levies require location, employee and capital facts; those additional amounts are not computed."]
  ++ (if !g.company.paymentsAbroad.isEmpty then ["The domestic fallback treats interest as loan interest (所得税法161(1)(10), 20.42%); bond/deposit interest and listed dividend rates are not distinguished. For 2025/26, an LK corporate payment with treaty=true may state jpSriLankaAssessedPayment=ordinaryTaxableCompanyDividend or residentBankInterest only for a documented, eligible treaty claim at payment, not attributable to a Japanese PE. The dividend class requires a Japan-resident corporate payer and an ordinary taxable dividend with no lower domestic rate."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => TaxKernel.K.«recipientState».str raw == "BR" && TaxKernel.K.«kind».str raw == "interest") then
    ["For BR interest, jpReliefAtSourceConfirmed attests an eligible Brazilian resident payee, a Japan-source art. 10 debt payment, full entitlement at withholding and no lower domestic rate. ordinaryInterest confirms a non-exempt payee and requires no connected Japanese PE. brazilWhollyOwnedPublicAgency identifies an incorporated art. 10(3) agency or instrumentality wholly owned by the Brazilian government, a political subdivision or a local authority, not simply a government-backed loan. State that the payment has no unseparated related-party excess. Other public payees and incomplete claims are not assessed for relief here."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => TaxKernel.K.«recipientState».str raw == "CL" && TaxKernel.K.«kind».str raw == "interest") then
    ["For CL interest, jpReliefAtSourceConfirmed attests a documented Japan-source art. 11 payment to a qualifying Chilean resident, entitlement on the entire payment and no lower domestic rate. Confirm beneficial ownership, no connected Japanese PE or fixed base, no unseparated excess and no principal-purpose issue. chileArticle11LenderClass is the legal finding, not an industry label: bank or insurer; qualifyingIndependentFinance meets the active, regular, unrelated lending and payer requirements; equipmentSellerCredit is debt from that enterprise's qualifying sale on credit; qualifyingFundedEnterprise meets both three-year funding and asset tests. other excludes all five categories. chileArticle11EquivalentLoanArrangement is the art. 11(4)/Protocol 6 determination, including linked loans and arrangements economically equivalent and intended to have a similar effect. Incomplete claims retain domestic withholding pending documentation."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => TaxKernel.K.«recipientState».str raw == "AM" && TaxKernel.K.«kind».str raw == "interest") then
    ["For AM interest, jpReliefAtSourceConfirmed certifies Armenian residence, a documented Japan-source treaty debt payment and entitlement at withholding on the entire amount, with no lower domestic rate. State beneficial ownership, no connected Japanese PE and no unseparated special-relationship excess. For 2025, armenianArticle8PublicInterest is the final art. 8(3),(4) determination for the recipient or publicly supported debt under the predecessor convention, including any necessary institutional agreement. For 2026, armenianArticle11PublicInterest is the separate art. 11(3) determination and no principal-purpose issue must be confirmed. False means neither public exemption applies under that year's provision. The other year's finding is not a substitute; missing facts retain domestic withholding pending documentation."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => ["CH", "DK", "ES"].contains (TaxKernel.K.«recipientState».str raw) && TaxKernel.K.«kind».str raw == "interest") then
    ["For CH/DK/ES interest, jpReliefAtSourceConfirmed certifies a documented Japan-source art. 11 debt payment to a qualifying resident, entitlement on the entire amount and no lower domestic rate. State beneficial ownership, no effective Japanese PE connection, no principal-purpose issue, and no unseparated related-party excess. CH also requires no connected Japanese fixed base and no interposed equivalent debt within art. 11(7). ordinaryInterest excludes the contingent or similar instruments in art. 11(2) and requires article11ResidenceOnlyEntitlementConfirmed under CH art. 22A, DK art. 21 or ES art. 28. contingentInterest denotes the instruments defined in art. 11(2), including returns linked to the debtor or a related person's receipts, asset values or distributions. Missing facts retain domestic withholding pending documentation."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => ["IL", "KR"].contains (TaxKernel.K.«recipientState».str raw) && TaxKernel.K.«kind».str raw == "dividend") then
    ["For IL/KR, jpReliefAtSourceConfirmed attests an art. 10 dividend from a Japanese resident company, recipient residence, entitlement documented at payment (including applicable third-jurisdiction PE restrictions), and no lower domestic rate. State beneficial ownership, no effective connection with a Japanese PE or fixed base, and no principal-purpose issue. For a company, sixMonthMinimumVotingSharesBeforePeriodEndBp is the minimum voting share throughout the six months immediately before the end of the accounting period for which profits are distributed; stake on the payment date is not a substitute. Missing facts retain domestic withholding, not a determination of final liability."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => TaxKernel.K.«recipientState».str raw == "PH" && ["dividend", "royalty"].contains (TaxKernel.K.«kind».str raw)) then
    ["For PH, jpReliefAtSourceConfirmed certifies Philippine residence, Japan source, an eligible payment documented at withholding and no lower domestic rate. State beneficial ownership and no effectively connected Japanese PE or fixed base. Dividend ownership fields are direct voting or issued shares throughout the six months immediately before payment, not holdings on payment day. Royalty class filmRoyalty means a cinematograph film; radioTelevisionFilmOrTape means films or tapes for broadcasting; otherArticle12Royalty confirms another art. 12(4) right. No gross cap is inferred for an unspecified class or a special-relationship excess. Incomplete claims retain domestic withholding, not final liability."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => ["AE", "AU"].contains (TaxKernel.K.«recipientState».str raw) && TaxKernel.K.«kind».str raw == "dividend") then
    ["For AE/AU dividends, treatyFacts.jpReliefAtSourceConfirmed certifies residence, Japan source, entitlement documented at payment, applicable limitation-on-benefits conditions and no lower domestic rate. State beneficial ownership, no connected Japanese PE and no principal-purpose issue. AE sixMonthMinimumDirectOrIndirectVotingSharesBp is the minimum through entitlement. AU directVotingPowerBp selects the ordinary tier, not the separate twelveMonthMinimumDirectVotingPowerAtEntitlementBp exemption. AU exemption classes certify the legal determinations under art. 10(3)(a), (b) or (c); none means all three inapplicable. payerDividendDeductible identifies a Japanese payer entitled to deduct dividends to beneficiaries; AU moreThanHalfAssetsJapaneseRealProperty includes direct and indirect assets. Missing facts retain domestic withholding, not a final liability determination."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => TaxKernel.K.«recipientState».str raw == "TH" && TaxKernel.K.«kind».str raw == "dividend") then
    ["For TH dividends, jpReliefAtSourceConfirmed certifies an ordinary Japan-source taxable distribution, Thai residence, treaty entitlement documented at payment and no lower domestic rate. State beneficial ownership, no effective Japanese PE connection and no principal-purpose issue. Both ceilings require the minimum voting share throughout the six months immediately before the distributing accounting period ends (sixMonthMinimumVotingSharesBeforePeriodEndBp). payerIndustrialUndertakingUnderArticle10 is the final payer classification under art. 10(3)(b) and Protocol 4, not the recipient's industry. Missing facts retain domestic withholding, not a determination of final liability."] else [])
  ++ (if (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any (fun raw => ["LV", "HU"].contains (TaxKernel.K.«recipientState».str raw)) then
    ["For LV dividends and HU royalties in 2025/26, treatyFacts.jpReliefAtSourceConfirmed attests a documented claim at payment, qualifying residence and Japan source, no connected PE/fixed base, relevant entitlement tests met and no lower domestic rate. Set beneficialOwner explicitly. LV company dividends require the payer deduction and article 22 entitlement determinations for the exemption; HU royalties require the industrial or cultural legal class and an arm's-length amount. Incomplete facts retain domestic withholding, not a determination of final treaty liability."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citSme.citTax { profit := 10000000, flags := ["sme"] } == 1664000
#guard cit.citTax { profit := 1000000 } == 232000
#guard (localCorp { profit := 1000000 }).due == 23800
#guard citTaxJ { profit := 1000999 } == 232000
-- 1,003,999 yen: base 1,003,000 x 23.2 % = 232,696 -> 232,600; local: 232,000 x 10.3 % = 23,896 -> 23,800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citTaxJ { profit := 1003999 } == 232600
#guard (localCorp { profit := 1003999 }).due == 23800
#guard wht.amount { kind := .interest, amount := 10000 } == 2042


-- Enterprise tax: 10 M yen income: 4M × 3.5% + 4M × 5.3% + 2M × 7% = 140K + 212K + 140K = 492K -> 492000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jigyozei { profit := 10000000, flags := ["sme"] } == 492000
-- size-based (no `sme` flag): 10 M x 1 % = 100000; special 260 % = 260000
#guard jigyozei { profit := 10000000 } == 100000
#guard tokubetsuJigyozei { profit := 10000000 } == 260000
-- Special: 492000 × 37% = 182040 -> 182000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tokubetsuJigyozei { profit := 10000000, flags := ["sme"] } == 182000
-- 5 M yen: 4M × 3.5% + 1M × 5.3% = 140K + 53K = 193000
#guard jigyozei { profit := 5000000, flags := ["sme"] } == 193000

end JpGlobal.Corporate
