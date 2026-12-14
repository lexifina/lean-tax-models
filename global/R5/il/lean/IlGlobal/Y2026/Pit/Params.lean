import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `IlTax/Params.lean` by y2026/tools/pit_copy.py (namespace IlTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Israel 2025: parameters with their sources

Global law holds no Israeli tax law (its Israel corpus is the Basic Laws). Statute texts: Hebrew Wikisource, the
publisher Global law uses for Israel (an unofficial consolidation that cites each amendment's Reshumot entry), at the
revision in force in mid-2025 (`../src/wikisource/`):
* פקודת מס הכנסה [נוסח חדש] (Income Tax Ordinance), revision 2935650 of 2025-05-27: s. 33א, 34, 36, 36א, 66(ג),
  120ב (with (ה): no indexation on 1 January 2025-2027, amounts "as on 1 January 2024", amendment תשפ״ה־2), 121,
  121ב, 125ב.
* חוק הביטוח הלאומי (National Insurance Law), revision 2946268 of 2025-06-29: s. 334(א), לוח י׳ (temporary table
  2025-2026), לוח י״א.
* חוק ביטוח בריאות ממלכתי (National Health Insurance Law), revision 2924411: s. 14(ב).
Official secondary: National Insurance Institute, "שיעורי דמי ביטוח ... לעובדים שכירים" (btl.gov.il, fetched
2026-11-20): employee rates with their start dates.
Not reached: the 2025 "הסכום הבסיסי" (the monthly maximum insurable income is 5 × it, לוח י״א), so no ceiling.
-/

namespace IlTax26
open TaxKernel

/-- ITO s. 121(א), (ב)(1) as tabulated for "2024–2027" (s. 120ב(ה): the 2025 amounts are those of 1 January 2024):
personal-exertion income "עד 84,120 10%; 84,121 עד 120,720 14%; 120,721 עד 193,800 20%; 193,801 עד 269,280 31%;
269,281 עד 560,280 35%; כל שקל נוסף 47%". (The running text of s. 121(א)(2) in this revision reads "מ־560,280 ... עד
542,160", an evident transcription slip: FINDINGS IL-S1.) -/
def exertionScale : Schedule :=
  -- Y2026: Economic Efficiency Law 2026 s. 5 (from 1.1.2026, s. 6): 20 % to 228,000, 31 % to 301,200
  Schedule.ofList [(0, 1000), (84120, 1400), (120720, 2000), (228000, 3100), (301200, 3500), (560280, 4700)]

-- provenance: property (well-formedness of the parameter record)
theorem exertionScale_valid : TaxKernel.Schedule.wf exertionScale = true := by decide

/-- ITO s. 121(א): other income (not personal exertion, under 60): 31 % to 269,280, 35 % to 560,280, 47 % above. -/
-- Y2026: Economic Efficiency Law 2026 s. 5: other income 31 % to 301,200
def otherScale : Schedule := Schedule.ofList [(0, 3100), (301200, 3500), (560280, 4700)]

-- provenance: property (well-formedness of the parameter record)
theorem otherScale_valid : TaxKernel.Schedule.wf otherScale = true := by decide

/-- ITO s. 121ב(א): "מס נוסף ... בשיעור של 3%" above 640,000 "(נקוב לשנת 2017 ...; בשנים 2024–2027, 721,560 ש״ח)";
(א1) (amendment תשפ״ה־2): a further 2 % on taxable income from capital sources above the same amount. -/
def surtaxThreshold : Int := 721560
def surtaxRate : Int := 300
def surtaxCapitalRate : Int := 200

/-- ITO s. 33א: "נקודת זיכוי" — 504 NIS (1987) "בשנים 2024–2027, 2,904 ש״ח" per tax year. -/
def creditPoint : Int := 2904
/-- s. 34: "שתי נקודות זיכוי" for a resident; s. 36: "1/4 נקודת זיכוי כזיכוי נסיעה"; s. 36א: "בחישוב המס של אשה
תובא בחשבון 1/2 נקודת זיכוי". In half-quarter units: points × 4. -/
def residentQuarters : Int := 9      -- 2 + 1/4 = 9/4
def womanQuarters : Int := 2         -- 1/2

/-- ITO s. 66(ג)(4)(א) (mother) and (5) (father): points per child by age at the end of the year, in quarters.
Mother: birth year 2½, ages 1-2 4½, age 3 3½, ages 4-5 2½, ages 6-17 2, the year of majority (18) ½.
Father: birth year 2½, ages 1-2 4½, age 3 3½, ages 4-5 2½, ages 6-17 1. -/
def motherChildQuarters (age : Nat) : Int :=
  if age == 0 then 10 else if age ≤ 2 then 18 else if age == 3 then 14 else if age ≤ 5 then 10
  else if age ≤ 17 then 8 else if age == 18 then 2 else 0
def fatherChildQuarters (age : Nat) : Int :=
  if age == 0 then 10 else if age ≤ 2 then 18 else if age == 3 then 14 else if age ≤ 5 then 10
  else if age ≤ 17 then 4 else 0

/-- ITO s. 125ב(1) (Amendment 187, Sefer HaChukim 2324, 6 Dec 2011, p. 46;
https://fs.knesset.gov.il/18/law/18_lsr_301335.pdf, sha256 fdeffa92f617be0ac388c142627431e7b8f51c1e2524c5043ed6876fbf822b82;
in force 2026): "דיבידנד בידי יחיד – 25%"; ITO s. 91(ב)(1) (Amendment 187, same law): real capital gain of a non-substantial individual capped at 25 % ("בשיעור שלא יעלה על 25%"). -/
def dividendRate : Int := 2500

/-- ITO s. 125ג(ג)(1) (Amendment 147, Sefer HaChukim 2023, 10 Aug 2005, s. 42, pp. 800-801;
https://fs.knesset.gov.il/16/law/16_lsr_299994.pdf, sha256 9f668be84bb82f9a7afbf67ef669fc146d68627c493de6375e3a48424b6146db;
left at 15 % when Amendment 187 s. 1(12) raised s. 125ג(ב) from 20 % to 25 %; in force 2026):
"על אף האמור בסעיף קטן (ב), שולמה הריבית על נכס שאינו צמוד למדד, או שהוא צמוד בחלקו לשיעור עליית המדד, כולו או חלקו,
או שאינו צמוד למדד עד לפדיון או עד להחזר, תחויב הכנסתו של היחיד מריבית במס בשיעור של 15%."
Conditions: individual non-business unindexed NIS interest modelled; CPI-linked 25 % track (s. 125ג(ב)), s. 125ג(ד)(1)-(6)
exceptions, and s. 125ד-125ה deductions have no canonical input flags (not modelled). -/
def interestRate : Int := 1500

/-! ## National insurance and health insurance (employee) -/

/-- NI Law s. 334(א) as amended (תשפ״ה): "מדרגת גבייה מופחתת – (החל משנת 2026): סכום של 7,522 שקלים חדשים, כשהוא
מעודכן ב־1 בינואר של כל שנה"; for 2025 the tables use "60% מהשכר הממוצע". The 2026 amount is 7,522 updated on
1 January 2026, so 7,522 is the amount of 2025. Confirmed in round D2 from the NII's dated table "שכר ממוצע לפי
סעיפים 1 ו-2 לחוק הביטוח הלאומי" (btl.gov.il, src/btl/d2/avg_wage.html, fetched 2026-11-20): from 1.01.2025 the average
wage under s. 2 for contributions ("דמי ביטוח") is 12,536 (change 0.0); 60 % x 12,536 = 7,521.6 -> 7,522. -/
-- Y2026: NI Law s. 334(a), CPI-indexed reduced band; NII 2026 employee rates table: 7,703 from 1.1.2026
def reducedBandMonth : Int := 7703

/-- NI Law s. 348 (א) with לוח י״א: income above "הסכום המרבי" (5 x the basic amount a month) is not counted. The NII's
dated table "הסכום הבסיסי לחישוב קצבאות" (src/btl/d2/basic_amount.html, fetched 2026-11-20): from 1.01.2025 "סכום בסיסי
3 ... וחישוב הכנסה מרבית לגביית דמי ביטוח" = 10,139: ceiling 5 x 10,139 = 50,695 a month (round D2). -/
-- Y2026: basic amount 3 from 1.1.2026 = 10,382 (NII table)
def niCeilingMonth : Int := 5 * 10382

/-- Child allowance (NI Law s. 66, 68; קצבת ילדים): the same NII table, from 1.01.2025 "בעד הילד הראשון, החמישי ואילך"
169 and "בעד הילד השני, השלישי והרביעי" 214 NIS a month (round D2). -/
-- Y2026: 173 / 219 from 1.1.2026 (NII table)
def childAllowance (k : Nat) : Int := if k == 0 || k ≥ 4 then 173 else 219

/-- NII rates for employees (btl.gov.il): national insurance "עובד ... 1.04% (החל ב- 01.01.2025)" on the reduced band
and "7% (החל ב- 01.01.2006)" above; health "3.23% (החל ב- 01.01.2025)" and "5.17% (החל ב- 01.02.2025)". National
Health Insurance Law s. 14(ב)(1): 5.17 % "(עד ועד בכלל 2024, 5%; בינואר 2025, 5.16%)". In hundredths of a bp. -/
def niLowcBp : Int := 10400
def niHighcBp : Int := 70000
def healthLowcBp : Int := 32300
-- Y2026: 5.17 % in January too (National Health Insurance Law s. 14 (b) (1): 5.16 % was January 2025 only)
def healthHighJancBp : Int := 51700
def healthHighcBp : Int := 51700

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Israel, 2026)
-- PwC Israel, Individual - Taxes on personal income (last reviewed 29 June 2026), 2026 annual brackets:
-- "0 84,120 ... 10; 84,120 120,720 ... 14; 120,720 228,000 ... 20; 228,000 301,200 ... 31; 301,200 560,280 ... 35;
-- 560,280 721,560 ... 47"; "a 3% surtax applies on annual taxable income exceeding ILS 721,560".
-- Expected tax by arithmetic on those bands (PwC's cumulative column still carries the 2025 amounts and is not used).
#guard exertionScale.tax Rule.unitHalfUp 84120 == 8412
#guard exertionScale.tax Rule.unitHalfUp 120720 == 13536
#guard exertionScale.tax Rule.unitHalfUp 560280 == 148362
#guard exertionScale.tax Rule.unitHalfUp 700280 == 214162
#guard surtaxThreshold == 721560 && surtaxRate == 300
-- PwC Israel, Corporate - Withholding taxes (29 June 2026): resident individuals, dividends "25/30", interest
-- "15% if the loan/interest is not linked to any index".
#guard dividendRate == 2500 && interestRate == 1500
end IlTax26
