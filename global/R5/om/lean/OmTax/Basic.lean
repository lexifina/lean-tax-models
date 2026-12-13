import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Oman 2025: no personal income tax yet (the 2025 law applies from 2028); Social Protection Law contributions

Sources (qanoon.om transcriptions of the Official Gazette, read 2026-11-20; `om/law/`):
* Royal Decree No. 56/2025 promulgating the Individuals' Income Tax Law (`qanoon_rd2025056.txt`), art. 4 of the
  decree: "ينشر هذا المرسوم في الجريدة الرسمية، ويعمل به من الأول من يناير ٢٠٢٨ م" (dated 22 June 2025): no personal
  income tax applies in 2025. The Income Tax Law (RD 28/2009, Global law `oman/national/acts/rd/2009/28`) taxes
  companies and establishments.
* Royal Decree No. 52/2023 promulgating the Social Protection Law, amended text (`qanoon_l2023052.txt`; the decree's
  art. 6 as amended by RD 60/2025): in force 1 January 2024.
  - art. 1(15) wage: "إجمالي الراتب أو الأجر الأساسي مضافا إليه جميع البدلات والعلاوات"; art. 1(16) contribution wage:
    the wage up to each branch's ceiling;
  - art. 52: pension contribution-wage ceiling "(٣٠٠٠) ثلاثة آلاف ريال عماني شهريا"; collection:
    "وتحتسب الاشتراكات من الأجر الشهري". Amounts collected above the ceiling may enter savings;
    job-security contributions are computed "بناء على الأجر" (no ceiling);
  - SPF executive regulation R/2023/7, arts. 9, 99(1), 110, in force for 2025 and 2026:
    art. 99(1) "كل مؤمن عليه تتجاوز اشتراكاته المسددة ... الاشتراكات المحتسبة على سقف أجر الاشتراك"
    enters savings automatically; art. 110 permits withdrawal of the excess at year end.
    Art. 9 caps annual contributions for self-employed, part-time, hourly/daily/piece/production/
    profit-share/sales-share and voluntarily insured categories: "يجب ألا يتجاوز إجمالي الاشتراكات السنوية".
    Input `annualContributionSettlement=true` means all wage earners belong to those art. 9 categories.
    Input `contributionCeilingExemptionNotice=true` means the art. 52 contribution notice exempts excess pay.
    Default: ordinary monthly-paid employment, gross contributions collected before savings withdrawal.
    Individual savings deposits/withdrawals and within-year pay variation are not modelled.
    Official source: https://www.mjla.gov.om/images/laws/file/Book595450.pdf (RD 52/2023, 19 July 2023,
    SHA256 0fe82f53c9a013d30f7375cd0112bfda10cdb8c4853565f0d4622956023a6c0e);
    https://www.mjla.gov.om/images/decisions/file/Book848307.pdf (R/2023/7, 31 December 2023,
    SHA256 1b1033b9484860d487b5a676fbb34141ca44cef9e25af102d68a3e775ab73a25).
    R/2024/12, R/2025/7 and R/2026/12 do not amend these contribution provisions;
  - art. 70(2): insured's share "(٧٫٥٪) سبعة ونصف في المائة من الأجر الشهري ... وفقا لحكم المادة (٥٢)";
  - art. 115-116(2): job security, compulsory for all Omanis working in Oman: insured's share "(٠٫٥٪)";
  - art. 139(1): savings scheme for non-Omanis, 9 % of the basic wage (financing of the scheme: start date set by
    the Fund's board; not an employee deduction); the other branches are employer-financed (art. 120 ff., 128).
* Not modelled: a Ministry of Finance subsidy of part of the insured's share (art. 71 last paragraph: by decision,
  not read). Default `"nationality": "national"` (an Omani employee); non-Omanis: 0.
-/

namespace OmTax
open TaxKernel

def nationality (c : HouseholdLine) : String := (c.str? "nationality").getD "national"

def ceiling : Int := 3000 * 12
-- RD 52/2023 art. 52: "وتحتسب الاشتراكات من الأجر الشهري"; art. 70(2): "(٧٫٥٪) سبعة ونصف".
def oldAge : Contribution := { name := "oldAgeDisabilityDeath", sched := Schedule.flat 750 }

-- provenance: property (well-formedness of the parameter record)
theorem oldAge_valid : TaxKernel.Contribution.wf oldAge = true := by decide
-- R/2023/7 art. 9: "يجب ألا يتجاوز إجمالي الاشتراكات السنوية"; RD 52/2023 art. 52: valid exemption notice.
def oldAgeAnnual : Contribution := Contribution.flatCapped "oldAgeDisabilityDeath" 750 ceiling

-- provenance: property (well-formedness of the parameter record)
theorem oldAgeAnnual_valid : TaxKernel.Contribution.wf oldAgeAnnual = true := by decide
def jobSecurity : Contribution := { name := "jobSecurity", sched := Schedule.flat 50 }      -- art. 116(2)

-- provenance: property (well-formedness of the parameter record)
theorem jobSecurity_valid : TaxKernel.Contribution.wf jobSecurity = true := by decide

def out (c : HouseholdLine) : Out :=
  let nat := nationality c
  let ws := if nat = "national" then c.adults.map (·.wages) else []
  let cappedAtSource := (c.bool? "annualContributionSettlement").getD false ||
      (c.bool? "contributionCeilingExemptionNotice").getD false
  -- R/2023/7 (31 Dec 2023) arts. 99(1), 110: excess above OMR 3,000/mo ceiling enters savings and may be withdrawn at year-end.
  let withdrawExcess := (c.bool? "omExcessSavingsWithdrawal").getD false
  let pensionCollection := if cappedAtSource then oldAgeAnnual else oldAge
  let oaCollected := sumInts (ws.map pensionCollection.amount)
  let oaCapped := sumInts (ws.map oldAgeAnnual.amount)
  let excessWithdrawn := if withdrawExcess && !cappedAtSource then oaCollected - oaCapped else 0
  let oa := oaCollected - excessWithdrawn
  let js := sumInts (ws.map jobSecurity.amount)
  let uns := if nat = "gcc" then ["GCC national: contributions follow the home state's law, not modelled"] else []
  let extraDetail := if withdrawExcess then [Out.d "savingsExcessWithdrawn" excessWithdrawn] else []
  let noteStr :=
    if withdrawExcess then
      "no personal income tax before 2028: RD 56/2025; employee contributions collected under RD 52/2023 art. 52, 70, 116; excess above OMR 3,000/mo ceiling withdrawn from savings under R/2023/7 art. 99(1), 110"
    else
      "no personal income tax before 2028: RD 56/2025; employee contributions collected under RD 52/2023 art. 52, 70, 116; annual settlement classes: R/2023/7 art. 9; savings allocation and withdrawals: art. 99, 110, not modelled"
  Out.make c "OM" "OMR" 0 (employeeSocial := oa + js)
    (detail := [Out.d "oldAgeDisabilityDeath" oa, Out.d "jobSecurity" js] ++ extraDetail ++ [Out.dStr "nationality" nat,
      Out.dStr "note" noteStr])
    (unsupported := uns)

def country : Country :=
  { code := "OM", name := "Oman (Omani employee)", currency := "OMR", year := "2025", compute := out }

end OmTax
