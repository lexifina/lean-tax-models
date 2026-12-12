import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Türkiye 2025: Kurumlar Vergisi (1200) and withholding on non-residents

Source: Kurumlar Vergisi Kanunu No. 5520, mevzuat.gov.tr consolidated PDF (`law/tr_5520.pdf`; current text whose
change notes date every amendment; the provisions used carry no change in force after 2025 except 32/C(2)(d), added
21/5/2026 and not used):
* art. 32(1) (7394/25, 2022): "Kurumlar vergisi, kurum kazancı üzerinden %25 oranında alınır" (banks, insurers and other
  financial institutions 30 %: flag `financial`).
* art. 32/C(1) (7524/36, 28/7/2024; domestic minimum corporate tax, first applied to 2025 earnings): the tax "indirim ve
  istisnalar düşülmeden önceki kurum kazancının %10'undan az olamaz" (the Article 5(1)(a) domestic-participation deduction is computed only on
  complete confirmed facts; other paragraph-2 categories remain unread).
* art. 9(1)(a): losses of the previous five years deducted in full.
* art. 5(1)(a): dividends from a full-taxpayer resident company exempt (any stake).
* art. 30(1)(b): "Serbest meslek kazançları" of a non-resident company are in the withholding base.
  Decision 2009/14593 art. 1(2): "Petrol arama faaliyetleri dolayısıyla sağlanacak kazançlardan % 5";
  "Diğerlerinden % 20". A generic service payment without this classification is unread.
  Decisions 9707 art. 3 (30 March 2025) and 11344 art. 3 (19 May 2026) amend art. 1(1)
  construction payments, leaving art. 1(2) unchanged in both model years.
-/

namespace TrGlobal
open TaxKernel TaxKernel.Global R5Common

/-! KVK art. 32(1) says “kurum kazancı üzerinden %25 oranında alınır” ordinarily,
and “kurumlar vergisi %30 oranında alınır” for listed institutions and the
companies operating as contracting parties on Law No. 3996 of 8 June 1994 build-operate-transfer
or Law No. 6428 of 21 February 2013 health partnership projects. Law 7524 arts. 35, 60(f) apply the
added project categories to ordinary 2025+ tax periods and special accounting
periods beginning in calendar 2025 or later; the official 2026 consolidation
retains the rate.
https://www.resmigazete.gov.tr/eskiler/2024/08/20240802-2.htm
SHA-256 0ef1e07bcad3f7785eebdb1af06eae4a20c468614bb0bb3777de712fb87fac23.
Conditions: owners/TR/CIT_30_PROJECT_SOURCE_2025_2026.md. -/
def ktProjectContractParty (co : Company) : Bool :=
  co.flags.contains "trLaw3996BuildOperateTransferContractPartyConfirmed" ||
    co.flags.contains "trLaw6428HealthPPPContractPartyConfirmed"

def ktProjectRateEligible (co : Company) : Bool :=
  ktProjectContractParty co && co.flags.contains "trProjectRatePeriodEligibleConfirmed"

def ktProjectRatePeriodUnread (co : Company) : Bool :=
  ktProjectContractParty co &&
    !(co.flags.contains "trProjectRatePeriodEligibleConfirmed") &&
    !(co.flags.contains "financial")

def ktRate (co : Company) : Int :=
  if co.flags.contains "financial" || ktProjectRateEligible co then 3000 else 2500

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ktRate { profit := 1000000 } == 2500
#guard ktRate { profit := 1000000, flags := ["financial"] } == 3000
#guard ktRate { profit := 1000000, flags := ["trLaw3996BuildOperateTransferContractPartyConfirmed", "trProjectRatePeriodEligibleConfirmed"] } == 3000
#guard ktRate { profit := 1000000, flags := ["trLaw6428HealthPPPContractPartyConfirmed", "trProjectRatePeriodEligibleConfirmed"] } == 3000
#guard ktProjectRatePeriodUnread { profit := 1000000, flags := ["trLaw3996BuildOperateTransferContractPartyConfirmed"] } == true
#guard ktRate { profit := 1000000, flags := ["trProjectParticipantWithoutContractParty"] } == 2500

def kv (co : Company) : CorpRegime :=
  { name := "Kurumlar Vergisi", sched := Schedule.flat (ktRate co), participationBp := 10000 }

/-! KVK art. 5(1)(a)(1) exempts income from a full-taxpayer company's
capital; art. 32/C(2)(a) removes the same income from the 10% minimum base.
Art. 32/C(5) suspends that minimum for the first three accounting periods.
Law 7524 arts. 36, 60(f) apply this from 2025; Law 7582 arts. 9, 14(b)
expand other paragraph-2 classes on eligible 2026 declarations. Narrow facts:
owners/TR/CIT_MIN_SOURCE_2025_2026.md. Official enacted text:
https://www.resmigazete.gov.tr/eskiler/2024/08/20240802-2.htm
SHA-256 0ef1e07bcad3f7785eebdb1af06eae4a20c468614bb0bb3777de712fb87fac23. -/
/-- The generated company-concept layer moves dividendsReceived into exemptIncome.
This explicit source amount survives in the raw company record in both year keys. -/
def ktDividendClaimedAmount (g : CanonGlobal) : Int :=
  TaxKernel.K.«trCITQualifiedDomesticDividendAmountConfirmed».int (g.raw.getObjValD TaxKernel.K.«company».name)

def ktDividendFlagsComplete (co : Company) : Bool :=
  if co.participationBp <= 0 then false
  else if co.interestExpense != 0 then false
  else if !co.paymentsAbroad.isEmpty then false
  else if !(co.flags.contains "trCITArt5aAllDividendsFromFullTaxpayerConfirmed") ||
      !(co.flags.contains "trCITCompleteAccountingFactsConfirmed") then false
  else
    let first := co.flags.contains "trCITFirstThreeAccountingPeriodsConfirmed"
    let beyond := co.flags.contains "trCITBeyondFirstThreeAccountingPeriodsConfirmed"
    if first == beyond then false
    else if first then true
    else co.flags.contains "trCITArt32C2OtherExclusionsAbsentConfirmed" &&
      co.flags.contains "trCITNoArt32C3OffsetsConfirmed" &&
      co.flags.contains "trCITNoDifferentMinimumRateDecisionAppliesConfirmed"

/-- Used on the original record in the 2025 unsupported diagnostic. -/
def ktDividendInputComplete (g : CanonGlobal) : Bool :=
  let co := g.company
  let q := ktDividendClaimedAmount g
  if q <= 0 then false
  else if co.dividendsReceived != q then false
  else if co.exemptIncome != 0 then false
  else ktDividendFlagsComplete co

/-- Used on the concept-adjusted record in the country corporate family. -/
def ktDividendAdjustedComplete (g : CanonGlobal) : Bool :=
  let co := g.company
  let q := ktDividendClaimedAmount g
  if q <= 0 then false
  else if co.dividendsReceived != 0 then false
  else if co.exemptIncome != q then false
  else ktDividendFlagsComplete co

def ktDividendAdjustedUnread (g : CanonGlobal) : Bool :=
  if ktDividendClaimedAmount g > 0 then !ktDividendAdjustedComplete g else false

/-- Art. 32/C(1),(2)(a),(5),(6): confirmed eligible participation income
leaves the minimum base; a new business has no domestic minimum tax. -/
def kvDue (co : Company) (qualifiedAmount : Int := 0) (firstThree : Bool := false) : Int :=
  let base := pos (co.profit + co.addBacks - pos qualifiedAmount)
  let minimum := if firstThree then 0 else divR .down (1000 * base) BP
  max ((kv co).citTax co) minimum

def whtNonResident : Wht :=
  { name := "Kurumlar vergisi kesintisi (dar mükellef)",
    rules := [.dividend, .interest, .royalty, .rent].flatMap fun k =>
      if k == .royalty then
        [{ kind := k, toCompany := some true, rateBp := 2000, statute := "KVK art. 30; Decision 2009/14593 art. 1(3)(b), (11), art. 2 (RG 3 February 2009): listed intangible-right payments to non-resident companies 20 %" },
         { kind := k, toCompany := some false, rateBp := 2000, statute := "GVK art. 94(4), (5)(a); Decision 2009/14592 art. 1(4), (5)(a), art. 2 (RG 3 February 2009): non-resident rights transfer or lease 20 %" }]
      else [{ kind := k, rateBp := 1500, statute := "KVK art. 30(1), (3) (15 %; Presidential decisions not read)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtNonResident_valid : TaxKernel.Global.Wht.wf whtNonResident = true := by decide

def serviceCategory (g : CanonGlobal) (i : Nat) : String :=
  strField (((TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList.getD i Lean.Json.null)) "serviceCategory"

/-- The payment record must identify professional income before the art. 1(2) rate can be applied. -/
def serviceWht (category : String) : Wht :=
  { whtNonResident with rules :=
      if category == "professional" then
        [{ kind := .services, toCompany := some true, rateBp := 2000,
           statute := "KVK art. 30(1)(b); Decision 2009/14593 art. 1(2)(b): non-resident company professional income other than petroleum exploration 20 % (2025/2026)" }]
      else if category == "petroleumExploration" then
        [{ kind := .services, toCompany := some true, rateBp := 500,
           statute := "KVK art. 30(1)(b); Decision 2009/14593 art. 1(2)(a): petroleum-exploration professional income of a non-resident company 5 % (2025/2026)" }]
      else [] }

def nonResidentCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    if p.kind == .services then (serviceWht (serviceCategory g i)).chargeOf p i
    else whtNonResident.chargeOf p i

def corporate : Family :=
  { name := "1200 kurumlar vergisi", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      let dividendComplete := ktDividendAdjustedComplete g
      let dividendAmount := if dividendComplete then ktDividendClaimedAmount g else 0
      let firstThree := co.flags.contains "trCITFirstThreeAccountingPeriodsConfirmed" &&
        !(co.flags.contains "trCITBeyondFirstThreeAccountingPeriodsConfirmed")
      (if ktProjectRatePeriodUnread co || ktDividendAdjustedUnread g then [] else
        [charge .cit "Kurumlar Vergisi" ((kv co).beforeLosses co) (fun _ => (kv co).taxableProfit co) (fun _ => kvDue co dividendAmount firstThree)
        (statute := s!"KVK art. 32(1) ({ktRate co / 100} %), art. 32/C (10 % minimum), art. 9 (losses), art. 5(1)(a)" ++
          (if ktProjectRateEligible co then "; Law 7524 arts. 35, 60(f): 30 % for a confirmed Law 3996/6428 contracting company in an eligible 2025-or-later tax period" else "") ++
          (if firstThree then "; KVK art. 32/C(5): minimum not applied during the confirmed first three accounting periods" else "") ++
          (if dividendComplete then "; KVK arts. 5(1)(a)(1), 32/C(2)(a): confirmed full-taxpayer domestic participation income excluded from ordinary and minimum bases" else ""))])
      ++ nonResidentCharges g }

def ktDividendScopeNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && decide (ktDividendClaimedAmount g > 0) && !(ktDividendInputComplete g) then
    ["KVK arts. 5(1)(a)(1), 32/C(2)(a),(5): dividend source, complete minimum-base conditions or accounting-period status not confirmed; CIT amount unread (grade C)"]
  else []

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true false false
  ++ (if g.entity == .company && ktProjectRatePeriodUnread g.company then
        ["KVK art. 32(1), Law 7524 arts. 35 and 60(f): project contracting-party category stated, but 2025-or-later ordinary tax period or special period beginning in calendar 2025 or later is not confirmed (grade C)"] else [])
  ++ ktDividendScopeNotes g
  ++ (if g.entity == .company && !(ktDividendInputComplete g) then ["KVK 32/C(2) exclusions from the minimum-tax base not modelled; royalty is taken as a non-resident rights transfer or lease: companies 20 % under Decision 2009/14593 art. 1(3)(b), (11), individuals 20 % under Decision 2009/14592 art. 1(4), (5)(a). Author professional income under GVK art. 18 and special recipient conditions are not computed. Service payments without `serviceCategory: professional` or `petroleumExploration` are unclassified and have no computed withholding; treaty reductions and Turkish-source conditions remain separate. Other payment categories retain their existing rules"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kvDue { profit := 1000000 } == 250000
-- losses wipe the regular tax; the 10 % minimum on profit before deductions remains
#guard kvDue { profit := 1000000, lossesForward := 900000 } == 100000
#guard kvDue { profit := 1000000, dividendsReceived := 400000, participationBp := 100 } == 150000
#guard kvDue { profit := 1000000, exemptIncome := 900000 } 900000 false == 25000


end TrGlobal
