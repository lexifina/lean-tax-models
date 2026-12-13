import KwTax.Basic

/-!
# KwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 22983), in force: in force 2026 (as last amended in held text): SIL 61/1976 art. 2 as amended by Law 9/2011: "الحد الأقصى للمرتب ... (1500) دينارا شهريا"; annual 1500x12 = 18,000. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫يكجن الحد األقصى للمرتب المنصجص عليه في هذا القانجن (‪ )1500‬د نا ار شهريا‪ ،‬ويججز للجزير‬". Reviewed. -/
theorem anchor_O2_KwTax_basicCeiling_doc : True := trivial
-- provenance: statute (SIL art. 2, KD 1,500 a month x 12 = 18,000)
#guard KwTax.basicCeiling == 18000
#guard KwTax.basicSalary 23456 == 18000

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 21730), in force: SIL art. 1(m)(2) note: Decision 3/1992 raised the minimum to KD 230 a month from 1993-01-01; annual 2,760; check wage 1,000 -> insured salary 2,760, 5 % = 138. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫(‪ )1‬لسنة ‪ 1983‬برفع الحد األدنى إلى (‪ )180‬د نا ار والحد األقصى إلى (‪ )950‬د نا ار وذلك اعتبا ار من ‪ ،1983/6/1‬ثم صدر القرار رقم‬ ‫(‪ )2‬لسنة ‪ 1986‬برفع الحد األقصى إلى (‪ )1000‬د نا ار وذلك اعتبا ار من ‪ ،1986/6/1‬ثم صدر القرار رقم (‪ )3‬لسنة ‪ 1992‬برفع الحد‬ ‫األقصى إلى (‪ )1250‬د‪.‬ك والحد األدنى إلى (‪ )230‬د‪.‬ك اعتبا ار من ‪،1993/1/1‬‬". Reviewed. -/
theorem anchor_O2_KwTax_basicMinimum_doc : True := trivial
-- provenance: statute (Decision 3/1992, KD 230 x 12 = 2,760; 2,760 x 5 % = 138)
#guard KwTax.basicSalary 1000 == 2760
#guard KwTax.basic 1000 == 138

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 29188), in force: SIL art. 11 first (a): employee monthly contribution 5 % of salary. Check 12,345 x 5 % = 617.25 -> 617 (down). PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫أ‪ -‬االشتراكات الشهرية التي تقتطع من مرتبات المؤمن عليهم وذلك بجاقع (‪.)% 5‬‬". Reviewed. -/
theorem anchor_O2_KwTax_basic_doc : True := trivial
-- provenance: statute (SIL art. 11 (a) 5 %; 12,345 x 5 % = 617.25 -> 617)
#guard KwTax.basic 12345 == 617

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 510315), in force: DL 128/1992 art. 1(3): supplementary insurance salary ceiling KD 1,250 a month (Decision 1/2005; Decision 6/2019 raised it to 1,500 only for optional supplementary insurance, not modelled); annual 15,000. Check wage 45,678: 45,678-18,000 = 27,678 capped 15,000. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫ويكجن الحد األقصى للمرتب في التأمين التكميلي (‪1250‬د‪.‬ك) شهريا‪ ،‬ويججز للجزير بعود مجافقوة مجلوس‬". Reviewed. -/
theorem anchor_O2_KwTax_suppMax_doc : True := trivial
-- provenance: statute (DL 128/1992 art. 1(3), KD 1,250 x 12 = 15,000; 45,678 - 18,000 capped at 15,000)
#guard KwTax.suppSalary 45678 == 15000
#guard KwTax.suppSalary 27777 == 9777

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 512360), in force: DL 128/1992 art. 4(a): employee supplementary contribution 5 % a month. Check wage 27,777: (27,777-18,000) x 5 % = 488.85 -> 488; wage 45,678: 15,000 x 5 % = 750. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫االشتراكات الدورية التي تقتطع من مرتبات المؤمن عليهم بجاقع (‪ )5%‬شهريا‪.‬‬". Reviewed. -/
theorem anchor_O2_KwTax_supplementary_doc : True := trivial
-- provenance: statute (DL 128/1992 art. 4(a) 5 %; 9,777 x 5 % = 488.85 -> 488; 15,000 x 5 % = 750)
#guard KwTax.supplementary 27777 == 488
#guard KwTax.supplementary 45678 == 750

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 541231), in force: Law 101/2013 art. 3 first (1): employee unemployment contribution 0.5 % of basic and supplementary salary. Check wage 45,678: (18,000+15,000) x 0.5 % = 165; wage 12,345: 61.725 -> 61. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫‪ -1‬االشتراكات الشهرية التي تقتطع من مرتبات المؤمن عليهم في التأمين األساساي والتاأمين التكميلاي‬ ‫بواقع (‪.)%0.5‬‬". Reviewed. -/
theorem anchor_O2_KwTax_unemployment_doc : True := trivial
-- provenance: statute (Law 101/2013 art. 3 (1) 0.5 %; 33,000 x 0.5 % = 165; 12,345 x 0.5 % = 61.725 -> 61)
#guard KwTax.unemployment 45678 == 165
#guard KwTax.unemployment 12345 == 61

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 554399), in force: reward fund law (amended by Law 62/2015) art. 4 (1): contribution of insured under SIL chapter III 2.5 % of salary capped at KD 1,500 (art. 3). Check 12,345 x 2.5 % = 308.625 -> 308; wage 23,456: 18,000 x 2.5 % = 450. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫‪ -1‬االشتراكات الشهرية التي تقتطع من مرتبات المؤمن عليهم الخاضعين ألحكام الباب الثالث من‬ ‫قانون التأمينات االجتماعية والمستفيدين الخاضعين ألحكام قانون معاشات ومكافآت التقاعد‬ ‫للعسكريين المشار إليهما بواقع (‪.)% 2.5‬‬". Reviewed. -/
theorem anchor_O2_KwTax_reward_doc : True := trivial
-- provenance: statute (reward fund art. 4(1) 2.5 %; 12,345 x 2.5 % = 308.625 -> 308; 18,000 x 2.5 % = 450)
#guard KwTax.reward 12345 == 308
#guard KwTax.reward 23456 == 450
