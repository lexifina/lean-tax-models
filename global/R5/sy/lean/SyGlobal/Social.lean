import TaxKernel.Global
import R5Common
import SyTax.Basic

/-!
# Syria: employer social insurance contributions (OECD 2200)

## 2025 key (preserved unchanged)
Social Insurance Law (Legislative Decree 92/1959 as amended, annotated to Legislative Decree 78/2001), unofficial
reprint on mohamah.net (`law/mohamah_57626.html`; no official consolidation reached), grade B:
* art. 21(a): work-injury insurance, "الاشتراكات الشهرية التي يؤديها صاحب العمل بواقع 3% من أجور عماله";
* art. 56(1): old-age, disability and death insurance, "الاشتراكات الشهرية التي يؤديها صاحب العمل بواقع 14% من أجور
  عماله" (art. 56(2): 7 % deducted from the worker).
Not applied on the 2025 key (`socialPre3q` kept unused; `socialUnsupported` reports unverified status).

## 2026 key (`social2026`)
Primary official sources (national social-security fund, `level := .social`):
1. Official General Organization for Social Insurance (`taminat.gov.sy`) consolidated text of Social Insurance Law
   No. 92 of 1959 as amended by Law No. 28 of 2014 (2015 official edition, active in 2026):
   * Part 1 (`http://taminat.gov.sy/ar/main_article.php?id=150`, archived 2026-03-09,
     SHA-256 `88e622786f69fc41a5e7c36fc7efd04611aec47f5d642af8dd71a96f3941c6c6`);
   * Part 2 (`http://taminat.gov.sy/ar/main_article.php?id=151`, archived 2026-01-14,
     SHA-256 `54a05ff6550be017ecfb851238b43f0abbffa932b5d3507294d93055fa4d8b9f`);
   * Official Guide to Insurance Contributions (`http://taminat.gov.sy/ar/main_article.php?id=48`, archived 2026-02-18,
     SHA-256 `725ff8b9706cf949ff91fa436bc19f138d47824dbe63bccd6683c20029ae4506`).
2. 2026 continuation: Presidential Decree No. 29 of 2026 (SANA 2026-02-09, `https://sana.sy/presidency/2397625/`)
   cites `قانون التأمينات الاجتماعية رقم (92) لعام 1959 وتعديلاته` as in force in 2026.
3. 2026 insurable wage floor & ceiling: Social Insurance Circular & Decision No. 1394 of 2026 (SANA 2026-05-16,
   `https://sana.sy/locals/2476913/`):
   `أن الحد الأدنى للاشتراك أصبح 12560 ليرة جديدة اعتباراً من الأول من حزيران 2026، فيما حُدد الحد الأعلى للاشتراك بمبلغ 211400 ليرة جديدة اعتباراً من التاريخ ذاته.`
   In canonical model SYP (= 100 x new SYP under Presidential Decree 293/2025 arts. 1, 3, 8):
   Jun-Dec 2026 floor = `1,256,000` SYP/mo (`SyTax.siFloor2026JunDec`),
   ceiling = `21,140,000` SYP/mo (`SyTax.siCeiling2026JunDec`).

### Statutory provisions and verbatim text (year in force: 2026)
* Scope — Art. 2(أولاً)(ب): `ب- العاملين الخاضعين لأحكام قانون العمل النافذ مهما كان عدد عمال المنشأة.` (modelled for
  non-company household adults with `wages > 0`).
* Employer old-age, invalidity and death insurance — Art. 53(1)(أ): **14 %** (`1400` bp):
  `أ‌ ــ (14%) من أجور العاملين الخاضعين لقانون التأمينات الاجتماعية الصادر بالقانون رقم (92) لعام 1959 وتعديلاته.`
* Employer work-injury insurance — Art. 19(آ): **3 %** (`300` bp):
  `آ ـ الاشتراكات الشهرية التي يؤديها صاحب العمل بواقع 3% من أجور عماله.`
* Employer monthly reserve fee — Art. 76: **0.1 %** (`10` bp = 1 per mille):
  `على كل صاحب عمل يخضع لأحكام هذا القانون أن يؤدي إلى المؤسسة رسماً شهرياً قدره (01%) واحد بالألف من الأجور التي تستحق للمؤمن عليهم.`
* Combined statutory employer share = **17.1 %** (`1710` bp), confirmed verbatim by Art. 72(ج)
  `( حصة صاحب العمل 17,1% من كتلة الرواتب والأجور)` and Art. 3(ج) `(حصة العامل وحصة صاحب العمل بواقع 24,1% )`
  (7 % worker + 17.1 % employer).
* Insurable wage floor and ceiling — Art. 73(أ):
  `يجب أن لا يقل الأجر المشترك عنه لدى المؤسسة عن الحد الأدنى العام للأجور, وألا يزيد على عشرة أمثال سقف الفئة الأولى للأجور المنصوص عليها في القانون الأساسي للعاملين في الدولة رقم (50) لعام 2004`.

### Provision conditions
* Compulsory coverage of Labour Law workers (Art. 2(أولاً)(ب)): modelled (`g.entity != .company`, `a.wages > 0`).
* Jun-Dec 2026 insurable wage floor & ceiling (Art. 73(أ), Decision 1394/2026): modelled (`insurableMonth2026`).
* Jan-May 2026 insurable wage limits: not modelled (unverified; unclamped matching `SyTax.socialMonth2026`).
* Exclusions for foreign diplomatic/international staff, foreign trainees <= 12 months, and dependent family members
  (Art. 2(ثانياً)): not modelled (no input flag).
* Discretionary work-injury reduction for employers with >= 100 workers providing direct medical care (Art. 21):
  not modelled (no input flag).
* 10 % employer pension rate for legacy civil-service pension transferees (Art. 53(1)(ب)): not modelled (no input flag).
-/

namespace SyGlobal
open TaxKernel TaxKernel.Global R5Common

def socialPre3q : Family :=
  { name := "2200 التأمينات الاجتماعية (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "اشتراكات التأمينات الاجتماعية (صاحب العمل): إصابات العمل 3 % + الشيخوخة والعجز والوفاة 14 %"
        "LD 92/1959 (Social Insurance Law) art. 21(a) 3 %, art. 56(1) 14 % (mohamah.net reprint, to LD 78/2001)" 1700 (-1) g }

/-- Pass 3q year-in-force audit: grade C. 2200 social insurance (employer) grade C (year-in-force audit, pass 3q): LD 92/1959 annotated to LD 78/2001 (unofficial reprint) is the version read; its 2025 version or amendment history was not reached, so the rule is not applied The family above is kept (`socialPre3q`) for a later re-cite;
it is not in the model. -/
def socialUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (·.wages > 0) then
    ["2200 social insurance (employer): not computed; current contribution rules and insurable wage limits are unverified",
     "SY employee contributions: computed on wages; current coverage, rate and insurable wage base are unverified"]
  else []

/-- 2026 employer old-age, invalidity and death rate: 14 % (1400 bp), Law 92/1959 as amended by Law 28/2014 art. 53(1)(أ). -/
def erPensionRateBp2026 : Int := 1400

/-- 2026 employer work-injury insurance rate: 3 % (300 bp), Law 92/1959 as amended by Law 28/2014 art. 19(آ). -/
def erInjuryRateBp2026 : Int := 300

/-- 2026 employer monthly reserve fee: 0.1 % (10 bp = 1 per mille), Law 92/1959 as amended by Law 28/2014 art. 76. -/
def erFeeRateBp2026 : Int := 10

/-- 2026 monthly insurable wage in canonical SYP (= 100 x new SYP, Presidential Decree 293/2025 art. 3) for month `i`
(0 = Jan .. 11 = Dec), under Law 92/1959 as amended by Law 28/2014 art. 73(أ) and Social Insurance Decision 1394/2026
(eff. 1 Jun 2026): unclamped for Jan-May (`i < 5`, limits unverified), clamped to `[1,256,000, 21,140,000]` SYP
for Jun-Dec (`i >= 5`), matching `SyTax.socialMonth2026`. -/
def insurableMonth2026 (i : Nat) (gross : Int) : Int :=
  if gross ≤ 0 then 0
  else if i < 5 then gross
  else min SyTax.siCeiling2026JunDec (max SyTax.siFloor2026JunDec gross)

/-- 2026 annual insurable wage summed over the 12 monthly payroll splits (`SyTax.overYear`). -/
def insurableAnnual2026 (annual : Int) : Int :=
  if annual ≤ 0 then 0 else SyTax.overYear insurableMonth2026 annual

/-- 2026 monthly employer social insurance contribution for rate `rateBp` (in basis points) in month `i`. -/
def employerSocialMonth2026 (rateBp : Int) (i : Nat) (gross : Int) : Int :=
  divR .down (rateBp * insurableMonth2026 i gross) BP

/-- 2026 annual employer social insurance contribution summed over the 12 monthly payroll splits. -/
def employerSocialAnnual2026 (rateBp annual : Int) : Int :=
  if annual ≤ 0 then 0 else SyTax.overYear (employerSocialMonth2026 rateBp) annual

private def erCharge2026 (name statute : String) (rateBp wages : Int) (idx : Nat) : Charge :=
  let base := insurableAnnual2026 wages
  charge .sscEmployer name base id (fun _ => employerSocialAnnual2026 rateBp wages)
    (event := s!"adult {idx + 1}") (level := .social) (bearer := .employer) (statute := statute)

/-- 2026 employer social insurance contributions (OECD 2200), total 17.1 % (14 % pension + 3 % work injury + 0.1 %
monthly reserve fee), Law 92/1959 as amended by Law 28/2014 arts. 19(آ), 53(1)(أ), 72(ج), 73(أ), 76 and Social
Insurance Decision 1394/2026 (eff. 1 Jun 2026). -/
def social2026 : Family :=
  { name := "2200 التأمينات الاجتماعية (employer, 2026)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        [erCharge2026
           "اشتراكات التأمينات الاجتماعية (صاحب العمل): الشيخوخة والعجز والوفاة 14 %"
           "Social Insurance Law 92/1959 as amended by Law 28/2014 art. 53(1)(أ) (14 %), art. 73(أ); SI Decision 1394/2026 (eff. 1 Jun 2026, floor 1,256,000 / ceiling 21,140,000 canonical SYP/mo)"
           erPensionRateBp2026 a.wages i,
         erCharge2026
           "اشتراكات التأمينات الاجتماعية (صاحب العمل): إصابات العمل 3 %"
           "Social Insurance Law 92/1959 as amended by Law 28/2014 art. 19(آ) (3 %), art. 73(أ); SI Decision 1394/2026 (eff. 1 Jun 2026, floor 1,256,000 / ceiling 21,140,000 canonical SYP/mo)"
           erInjuryRateBp2026 a.wages i,
         erCharge2026
           "اشتراكات التأمينات الاجتماعية (صاحب العمل): رسم احتياطي شهري 0.1 %"
           "Social Insurance Law 92/1959 as amended by Law 28/2014 art. 76 (0.1 % = 1 per mille), art. 73(أ); SI Decision 1394/2026 (eff. 1 Jun 2026, floor 1,256,000 / ceiling 21,140,000 canonical SYP/mo)"
           erFeeRateBp2026 a.wages i]).flatten }

def socialUnsupported2026 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.wages > 0) then
    ["2200 social insurance (employer, 2026): computed at 17.1 % (14 % pension art. 53(1)(أ), 3 % work injury art. 19(آ), 0.1 % reserve fee art. 76, Law 92/1959 as amended by Law 28/2014) with Jun-Dec 2026 insurable limits (Decision 1394/2026); Jan-May 2026 limits, art. 2(ثانياً) exclusions, art. 21 work-injury reduction (>=100 workers), and art. 53(1)(ب) 10 % legacy civil-service rate are not modelled"]
  else []

-- Unit checks for 2026 employer social insurance (0, 0.5x, 1x, 2x, 5x ref wage 18M, and above-ceiling 300M)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerSocialAnnual2026 erPensionRateBp2026 0 == 0
#guard employerSocialAnnual2026 erPensionRateBp2026 9000000 == 1755880
#guard employerSocialAnnual2026 erInjuryRateBp2026 9000000 == 376260
#guard employerSocialAnnual2026 erFeeRateBp2026 9000000 == 12542
#guard employerSocialAnnual2026 erPensionRateBp2026 18000000 == 2520000
#guard employerSocialAnnual2026 erInjuryRateBp2026 18000000 == 540000
#guard employerSocialAnnual2026 erFeeRateBp2026 18000000 == 18000
#guard employerSocialAnnual2026 erPensionRateBp2026 36000000 == 5040000
#guard employerSocialAnnual2026 erInjuryRateBp2026 36000000 == 1080000
#guard employerSocialAnnual2026 erFeeRateBp2026 36000000 == 36000
#guard employerSocialAnnual2026 erPensionRateBp2026 90000000 == 12600000
#guard employerSocialAnnual2026 erInjuryRateBp2026 90000000 == 2700000
#guard employerSocialAnnual2026 erFeeRateBp2026 90000000 == 90000
#guard employerSocialAnnual2026 erPensionRateBp2026 300000000 == 38217200
#guard employerSocialAnnual2026 erInjuryRateBp2026 300000000 == 8189400
#guard employerSocialAnnual2026 erFeeRateBp2026 300000000 == 272980

end SyGlobal
