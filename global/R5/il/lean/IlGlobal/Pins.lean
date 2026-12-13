import IlGlobal.Y2026.Pit.Params
/-! O7C pins (13 Dec 2026): literals the +1 probe left alive (probe/il.survivors.tsv), pinned to the 2026 text.
Text: law/il_ito.txt (Income Tax Ordinance [New Version], Hebrew Wikisource consolidation, the source this model uses
for Israel; sha256 b87f2cf437ccfed35c3164681f4fc7ee015a111633454622751930c8894b81b6). Expected values are typed from
the text (shekels x1, rates x100 per point), not from the model. -/
open TaxKernel

/- s. 121 (ב)(1) "(הסכומים מתואמים לשנים 2026–2027)": "מ־84,120 השקלים החדשים הראשונים – 10%"; "84,121 ... עד 120,720
   – 14%"; "120,721 ... עד 228,000 – 20%"; "228,001 ... עד 301,200 – 31%"; s. 121 (א)(2) "301,201 ... עד 560,280 – 35%";
   (3) "כל שקל נוסף – 47%". -/
-- provenance: statute (ITO s. 121 (א), (ב)(1), 2026-2027 amounts, law/il_ito.txt lines 4351-4358)
theorem pin_IlTax26_exertionScale : IlTax26.exertionScale =
    Schedule.ofList [(0, 10 * 100), (84120, 14 * 100), (120720, 20 * 100), (228000, 31 * 100), (301200, 35 * 100), (560280, 47 * 100)] := by decide
/- s. 121 (א)(1)-(3): "מ־301,200 השקלים החדשים הראשונים – 31%"; "301,201 ... עד 560,280 – 35%"; "כל שקל נוסף – 47%". -/
-- provenance: statute (ITO s. 121 (א), law/il_ito.txt lines 4351-4353)
theorem pin_IlTax26_otherScale : IlTax26.otherScale =
    Schedule.ofList [(0, 31 * 100), (301200, 35 * 100), (560280, 47 * 100)] := by decide
/- s. 121ב (א): "מס נוסף ... בשנים 2024–2027, 721,560 ש״ח" ... "בשיעור של 3%" (amount frozen for 2026 by s. 120ב (ה)(1)). -/
-- provenance: statute (ITO s. 121ב (א), law/il_ito.txt line 4456)
theorem pin_IlTax26_surtax : IlTax26.surtaxThreshold = 721560 ∧ IlTax26.surtaxRate = 3 * 100 := by decide
/- s. 1 "נקודת זיכוי" – "בשנים 2024–2027, 2,904 ש״ח". -/
-- provenance: statute (ITO s. 1 definition, law/il_ito.txt line 1563)
theorem pin_IlTax26_creditPoint : IlTax26.creditPoint = 2904 := by decide
/- s. 125ב (1): "דיבידנד בידי יחיד – 25%"; s. 125ג (ג)(1): interest on an unindexed asset "במס בשיעור של 15%". -/
-- provenance: statute (ITO ss. 125ב (1), 125ג (ג)(1), law/il_ito.txt from line 4512)
theorem pin_IlTax26_capitalRates : IlTax26.dividendRate = 25 * 100 ∧ IlTax26.interestRate = 15 * 100 := by decide
/- s. 66 (ג)(4)(א) (mother), in quarter points: "2 1/2 נקודות זיכוי ... בשנת לידתו" (age 0: 10), "1/2 נקודת זיכוי ... בשנת
   בגרותו" (18: 2), "4 1/2 ... ועד לשנת המס שבה מלאו לו שנתיים" (1-2: 18), "3 1/2 ... שלוש שנים" (3: 14), "2 1/2 ...
   ארבע שנים וחמש שנים" (4-5: 10), "שתי נקודות זיכוי ... החל בשנת המס שבה מלאו לו שש שנים ועד לשנת המס שקדמה לשנת
   בגרותו" (6-17: 8); s. 40 (ב)(3) "שנת בגרות – שנת המס שבה מלאו לילד שמונה עשרה שנים"; 19 and over: 0.
   s. 66 (ג)(5) (father): (א) birth year 2 1/2, (ב) 1-2: 4 1/2, 3: 3 1/2, 4-5: 2 1/2, (ג) "נקודת זיכוי אחת ... החל בשנת
   המס שבה מלאו לו שש שנים ועד לשנת המס שקדמה לשנת בגרותו" (6-17: 4); 18 and over: 0. Ages 0..19 listed. -/
-- provenance: statute (ITO s. 66 (ג)(4)(א), (5), s. 40 (ב)(3), law/il_ito.txt from line 2454)
theorem pin_IlTax26_childQuarters :
    (List.range 20).map IlTax26.motherChildQuarters = [10, 18, 18, 14, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 0] ∧
    (List.range 20).map IlTax26.fatherChildQuarters = [10, 18, 18, 14, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0] := by decide
