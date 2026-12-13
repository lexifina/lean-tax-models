import LbTax.Basic

/-!
# LbTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_budget324_2024_art46-50.txt (sha256 57f2017ac55d8800, offset 2188), in force: Budget Law no. 324 of 2024 (Legiliban text) art. 47-48 amending the Income Tax Law (DL 144/1959) arts. 31, 58 / 59; in force for 2024 and later years (no later amendment in the saved texts): salary scale: "عدل الضريبة بالنسبة للرواتب والأجور كما يأتي: 2% (اثنان بالمئة) عن قسم الواردات الصافية الخاضعة للضريبة الذي لا يتجاوز /360.000.000/ ل.ل. ثلاثماية وستون مليون ليرة لبنانية. 4% (أربعة بالمئة) عن قسم الواردات الصافية الخاضعة للضريبة الذي يزيد عن /360.000.000/ ل.ل. ثلاثماية وستون مليون ليرة لبنانية ولا يتجاوز /900.000.000/ ل.ل. تسعماية مليون ليرة لبنانية. 7% (سبعة بالمئة) عن قسم الواردات الصافية الخا". Reviewed. -/
theorem anchor_LbTax_sched : LbTax.sched = TaxKernel.Schedule.ofList [(0, 2 * 100), (360000000, 4 * 100), (900000000, 7 * 100), (1800000000, 11 * 100), (3600000000, 15 * 100), (7200000000, 20 * 100), (13500000000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_budget324_2024_art46-50.txt (sha256 57f2017ac55d8800, offset 399), in force: Budget Law no. 324 of 2024 (Legiliban text) art. 46 replacing ITL (DL 144/1959) art. 32 (rates on business and professional profits), in force for 2024 and later years (no later amendment in the saved texts): "حدد معدل الضريبة على أرباح المهن التجارية والصناعية وغير التجارية على الصورة التالية: 4% (أربعة بالمئة) عن القسم الخاضع للضريبة الذي لا يتجاوز /540.000.000/ل.ل. خمسماية وأربعون مليون ليرة لبنانية. 7% (سبعة بالمئة) عن القسم الخاضع للضريبة الذي يزيد عن /540.000.000/ل.ل. خمسماية وأربعون مليون ليرة لبنانية ولا يتجاوز /1.440.000.000/ل.ل. مليار وأربعماية وأربعون ليرة لبنانية. 12% (اثنا عشر بالمئة) عن ال". Reviewed. -/
theorem anchor_LbTax_title1Sched : LbTax.title1Sched = TaxKernel.Schedule.ofList [(0, 4 * 100), (540000000, 7 * 100), (1440000000, 12 * 100), (3240000000, 16 * 100), (6240000000, 21 * 100), (13500000000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_budget324_2024_art46-50.txt (sha256 57f2017ac55d8800, offset 4504), in force: Budget Law 324/2024 art. 49 amending ITL art. 31, in force from 2024, unchanged for 2026 in the saved texts: "لكل شخص طبيعي من الـمكلفين مبلغ /450.000.000/ل.ل. أربعماية وخمسون مليون ليرة لبنانية، ويضاف إلى هـذا التـنـزيـل مبـلـغ /225.000.000/ مايتان وخمس وعشرون مليون ليرة لبنانية للـمكلف الـمتزوج و/45.000,000/" -- text 450000000 x 1 = 450000000. Reviewed. -/
theorem anchor_LbTax_single : LbTax.single = 450000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_budget324_2024_art46-50.txt (sha256 57f2017ac55d8800, offset 4504), in force: Budget Law 324/2024 art. 49 amending ITL art. 31, in force from 2024, unchanged for 2026 in the saved texts: "لكل شخص طبيعي من الـمكلفين مبلغ /450.000.000/ل.ل. أربعماية وخمسون مليون ليرة لبنانية، ويضاف إلى هـذا التـنـزيـل مبـلـغ /225.000.000/ مايتان وخمس وعشرون مليون ليرة لبنانية للـمكلف الـمتزوج و/45.000,000/" -- text 225000000 x 1 = 225000000. Reviewed. -/
theorem anchor_LbTax_married : LbTax.married = 225000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_budget324_2024_art46-50.txt (sha256 57f2017ac55d8800, offset 4504), in force: Budget Law 324/2024 art. 49 amending ITL art. 31, in force from 2024, unchanged for 2026 in the saved texts: "لكل شخص طبيعي من الـمكلفين مبلغ /450.000.000/ل.ل. أربعماية وخمسون مليون ليرة لبنانية، ويضاف إلى هـذا التـنـزيـل مبـلـغ /225.000.000/ مايتان وخمس وعشرون مليون ليرة لبنانية للـمكلف الـمتزوج و/45.000,000/". Reviewed. -/
theorem anchor_LbTax_perChild_a28 : LbTax.perChild = 45000000 := by decide
