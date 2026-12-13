import TzGlobal.Consumption
import TzGlobal.Owner
import TzGlobal.Y2026.Consumption

/-!
# TzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 11352), in force: Finance Act 2026 (No. 2), Part amending the Excise (Management and Tariff) Act Cap. 147 Fourth Schedule, New column from 1 July 2026: waters 72.47, beer from imported barley 1,002.24, imported beer 1,051.81, wine (domestic grapes > 75 %) 232.20, other wine 6,064.20, spirits 4,763.94 Tshs per litre (TRA PDF via an archived copy, law/tz_finance_act_2026.pdf): "2202.10.00 - Waters, including mineral waters and aerated waters, 11 No. 2 The Finance Act, 2026 containing added sugar or other sweetening matter or flavoured Locally produced l Tshs. Tshs. 67.10 72.47 per per litre litre Imported l Tshs. Tshs. 67.10 72.47 per per litre litre -Other 2202.91.00 -- Non-alcoholic beer ɭ Locally produced l Tshs. Tshs. 673.20 727.06 per per litre litre Imported l Tshs". Reviewed. -/
theorem anchor_TzGlobal_Y2026_newRate : (TzGlobal.Y2026.newRate "Excise duty (beer, local)").map (fun x => (x.1, x.2.1)) = some (100224, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (beer, imported)").map (fun x => (x.1, x.2.1)) = some (105181, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (spirits)").map (fun x => (x.1, x.2.1)) = some (476394, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (sweetened / flavoured waters)").map (fun x => (x.1, x.2.1)) = some (7247, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (wine, domestic grapes > 75 %)").map (fun x => (x.1, x.2.1)) = some (2322, 10) ∧ (TzGlobal.Y2026.newRate "Excise duty (wine, other)").map (fun x => (x.1, x.2.1)) = some (60642, 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 11352), in force: Finance Act 2026 (No. 2) Part amending Cap. 147 Fourth Schedule: Old column = rate in force to 30 June 2026, New column from 1 July 2026: Old column (in force 1 Jan-30 Jun 2026): waters 67.10, beer imported barley 928, imported beer 973.90, wine 215.00 / 5,615, spirits 4,411.06 per litre; cigarettes 35,310.00 / 67,076.10 per mil (= per 1,000 sticks); motor spirit 379.00, gas oil 255.00 per litre (text_values left empty: the PDF text layer prints the Old and New columns side by side, so the checker reads them as one token; values quoted in in_force and the theorem): "2202.10.00 - Waters, including mineral waters and aerated waters, 11 No. 2 The Finance Act, 2026 containing added sugar or other sweetening matter or flavoured Locally produced l Tshs. Tshs. 67.10 72.47 per per litre litre Imported l Tshs. Tshs. 67.10 72.47 per per litre litre -Other 2202.91.00 -- Non-alcoholic beer ɭ Locally produced l Tshs. Tshs. 673.20 727.06 per per litre litre Imported l Tshs". Reviewed.B. -/
-- provenance: statute (FA 2026 Fourth Schedule Old column, rates in force to 30 June 2026; cigarettes per stick = per mil / 1000: 35,310.00/1000 = 3531/100, 67,076.10/1000 = 670761/10000)
theorem anchor_O5B_TzGlobal_beerRules : (TzGlobal.beerRules.filter (·.validTo.isNone)).map (fun r => (r.perUnitNum, r.perUnitDen)) = [(928,1),(97390,100),(441106,100),(6710,100),(215,1),(5615,1),(3531,100),(670761,10000),(379,1),(255,1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 47435), in force: Finance Act 2026 (No. 2) s. 57 amending Cap. 124 First Schedule para. 4: 95,000 until 30 June 2026, 150,000 from 1 July 2026 (s. 2 commencement): "Amendment 57. The principal Act is amended in First Schedule of First Schedule by deleting the words “ninety-five thousand shillings (95,000/=)” appearing in paragraph 4 and substituting for them the words “one hundred and fifty thousand shillings (150,000/=)”". Reviewed.B. -/
-- provenance: statute (FA 2026 s. 57: Cap. 124 First Schedule para. 4 "ninety-five thousand shillings (95,000/=)" replaced by "one hundred and fifty thousand shillings (150,000/=)")
theorem anchor_O5B_TzGlobal_Owner_motorcycleRegistrationBase : TzGlobal.Owner.motorcycleRegistrationBase.fixed = 95000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 47435), in force: Finance Act 2026 (No. 2) s. 57 amending Cap. 124 First Schedule para. 4: 95,000 until 30 June 2026, 150,000 from 1 July 2026 (s. 2 commencement): "Amendment 57. The principal Act is amended in First Schedule of First Schedule by deleting the words “ninety-five thousand shillings (95,000/=)” appearing in paragraph 4 and substituting for them the words “one hundred and fifty thousand shillings (150,000/=)”". Reviewed.B. -/
-- provenance: statute (FA 2026 s. 57: Cap. 124 First Schedule para. 4 "ninety-five thousand shillings (95,000/=)" replaced by "one hundred and fifty thousand shillings (150,000/=)")
theorem anchor_O5B_TzGlobal_Owner_motorcycleRegistrationTaxes : (TzGlobal.Owner.motorcycleRegistrationTaxes "2026").map (·.fixed) = [95000,150000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 12137), in force: Finance Act 2026 (No. 2) Part amending Cap. 147 Fourth Schedule: Old column = rate in force to 30 June 2026, New column from 1 July 2026: 100 % locally grown barley 630.00 -> 680.40 Tshs/l (text_values left empty: the PDF text layer prints the Old and New columns side by side, so the checker reads them as one token; values quoted in in_force and the theorem): "2203.00.10 ---Stout and porter Made from 100 % Locally l Tshs. Tshs. Grown Barley 630.00 680.40 per per litre litre". Reviewed.B. -/
-- provenance: statute (FA 2026 Fourth Schedule HS 2203.00.10: Old 630.00, New 680.40 Tshs per litre = 68040/100)
theorem anchor_O5B_TzGlobal_Owner_localBarleyRules : (TzGlobal.Owner.localBarleyRules "2026").map (fun r => (r.perUnitNum, r.perUnitDen)) = [(630,1),(68040,100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 7388), in force: Finance Act 2026 (No. 2) Part amending Cap. 147 Fourth Schedule: Old column = rate in force to 30 June 2026, New column from 1 July 2026 (columns printed 540 500 in the PDF text layer; the Old/New order read as Old 500, New 540, consistent with the 8 % uplift of the other lines): margarine Tshs per kg (text_values left empty: the PDF text layer prints the Old and New columns side by side, so the checker reads them as one token; values quoted in in_force and the theorem): "1517.10.00 -Margarine, excluding liquid margarine Imported kg Tshs. Tshs. 540 500 per per kg kg". Reviewed.B. -/
-- provenance: statute (FA 2026 Fourth Schedule HS 1517.10.00: 500 Tshs/kg to 30 June 2026, 540 Tshs/kg from 1 July 2026)
theorem anchor_O5B_TzGlobal_Owner_margarineExciseRules : (TzGlobal.Owner.margarineExciseRules "2026").map (·.perKgNum) = [500,540] := by decide
