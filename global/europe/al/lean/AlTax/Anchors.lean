import AlTax.Params

/-!
# AlTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-024_gl_20261212.md (sha256 e201cf7954ea9780, offset 25), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 24 (1): "1. Të ardhurat e tatueshme nga punësimi tatohen me normat progresive të mëposhtme: Baza tatimore vjetore Norma tatimore 0 - 2 040 000 lekë 13% Mbi 2 040 000 lekë 23%". Reviewed. -/
theorem anchor_AlTax_empSchedule : AlTax.empSchedule = TaxKernel.Schedule.ofList [(0, 13 * 100), (2040000, 23 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-024_gl_20261212.md (sha256 e201cf7954ea9780, offset 191), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 24 (2): "2. Të ardhurat neto të tatueshme (fitimi i tatueshëm) nga biznesi për individët tregtarë dhe të vetëpunësuarit tatohen me normat progresive të mëposhtme: Baza tatimore vjetore Norma tatimore 0 - 14 000 000 lekë 15% Mbi 14 000 000 lekë 23%". Reviewed. -/
theorem anchor_AlTax_busSchedule : AlTax.busSchedule = TaxKernel.Schedule.ofList [(0, 15 * 100), (14000000, 23 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-024_gl_20261212.md (sha256 e201cf7954ea9780, offset 430), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 24 (3) (a): "3. Të ardhurat nga investimi tatohen me normat e mëposhtme: a) të ardhurat nga dividentët 8%;". Reviewed. -/
theorem anchor_AlTax_dividendRate : AlTax.dividendRate = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-024_gl_20261212.md (sha256 e201cf7954ea9780, offset 490), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 24 (3) (b): "a) të ardhurat nga dividentët 8%; b) çdo zë tjetër i të ardhurave nga investimi 15%.". Reviewed. -/
theorem anchor_AlTax_investmentRate : AlTax.investmentRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-022_gl_20261212.md (sha256 5c165ec0623542b1, offset 178), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 22 (1) (a)-(c): "a) një shumë prej 600 000 lekësh nëse të ardhurat vjetore janë deri 600 000 lekë, ose një shumë prej 50.000 lekësh në muaj nëse të ardhurat mujore janë deri në 50.000 lekë; b) një shumë prej 420 000 lekësh nëse të ardhurat vjetore janë mbi 600 000 lekë deri në 720 000 lekë, ose një shumë prej 35.000 lekësh në muaj nëse të ardhurat mujore janë mbi 50.000 lekë deri në 60.000 lekë; c) një shumë prej ". Reviewed. -/
theorem anchor_AlTax_personalDeduction : AlTax.personalDeduction 600000 = 600000 ∧ AlTax.personalDeduction 600001 = 420000 ∧ AlTax.personalDeduction 720000 = 420000 ∧ AlTax.personalDeduction 720001 = 360000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-022_gl_20261212.md (sha256 5c165ec0623542b1, offset 728), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 22 (1) (ç): "ç) një shumë kompensimi për çdo fëmijë në ngarkim të tij më pak se 18 vjeç prej 48 000 lekësh.". Reviewed. -/
theorem anchor_AlTax_childDeduction : AlTax.childDeduction = 48000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-022_gl_20261212.md (sha256 5c165ec0623542b1, offset 728), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 22 (1) (ç) (under 18): "ç) një shumë kompensimi për çdo fëmijë në ngarkim të tij më pak se 18 vjeç prej 48 000 lekësh.". Reviewed. -/
theorem anchor_AlTax_childAgeLimit : AlTax.childAgeLimit = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-069_gl_20261212.md (sha256 f9460c3ea70f7b3b, offset 1608), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 69 (1) (dh) (to 31.12.2029): "dh) për: i. individët tregtarë; ii. të vetëpunësuarit, si dhe; iii. entitetet: me të ardhura bruto deri 14 milionë lekë në vit, norma e tatimit mbi të ardhurat 0% do të aplikohet deri më 31 dhjetor 2029.". Reviewed. -/
theorem anchor_AlTax_busZeroLimit : AlTax.busZeroLimit = 14 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_tatime_paga_min_max_2026_20261127.txt (sha256 0f109518bcfbe34b, offset 499), in force: Administrata Tatimore, "Nga 1 janari 2026, rritet paga minimale dhe maksimale" (tatime.gov.al, published 14.01.2026; copied by A25 from exchange/law/AL + ARCHIVE_INDEX): minimum monthly wage from 1.1.2026 50,000 lekë: "paga minimale mujore në shkallë vendi, duke filluar nga data 1 janar 2026, është 50,000 lekë". Reviewed. -/
theorem anchor_AlTax_minWage2026_a25 : AlTax.minWage2026 = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_tatime_paga_min_max_2026_20261127.txt (sha256 0f109518bcfbe34b, offset 910), in force: Administrata Tatimore, "Nga 1 janari 2026, rritet paga minimale dhe maksimale" (tatime.gov.al, published 14.01.2026; copied by A25 from exchange/law/AL + ARCHIVE_INDEX): maximum contribution wage 186,416 lekë a month from 1.1.2026: "Si rrjedhojë edhe paga maksimale rritet me të njëjtën vlerë prej 10,000 lekë, duke shkuar në 186,416 lekë në muaj nga 176,416 lekë". Reviewed. -/
theorem anchor_AlTax_maxWage2026_a25 : AlTax.maxWage2026 = 186416 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 20998), in force: VKM 77/2015 Kreu III, employee 9.5%; in force 2026: "24.5% të pagës bruto, sipas listëpagesës, ku pjesa e punëdhënësit të jetë 15.0% dhe pjesa e të punësuarit 9.5%". Reviewed. -/
theorem anchor_AlTax_ssEmployee_o3 : AlTax.ssEmployee = 950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 21298), in force: VKM 77/2015 Kreu III, health employee 1.7%; in force 2026: "3.4% të pagës bruto, sipas listëpagesës, ku pjesa e punëdhënësit të jetë 1.7% dhe pjesa e të punësuarit 1.7%". Reviewed. -/
theorem anchor_AlTax_healthEmployee_o3 : AlTax.healthEmployee = 170 := by decide
