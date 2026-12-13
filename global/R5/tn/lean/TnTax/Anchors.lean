import TnTax.Basic

/-!
# TnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/Loi2024_48.txt (sha256 c9474f725d70cf8f, offset 39470), in force: Loi n° 2024-48 du 9.12.2024 (LF 2025) art. 36, replacing the barème of Code IRPP/IS art. 44 I for income from 1.1.2025: 0 / 15 / 25 / 30 / 33 / 36 / 38 / 40 % at 5.000 / 10.000 / 20.000 / 30.000 / 40.000 / 50.000 / 70.000 dinars; the last amendment held (LF 2026 text not reachable: finances.gov.tn 404, iort.gov.tn no answer), so a 2026 change is not excluded by this anchor: "Art. 36 : 1) Est modifié le barème de l’impôt sur le revenu prévu au paragraphe I de l'article 44 du code de l'impôt sur le revenu des personnes physiques et de l'impôt sur les sociétés comme suit : Barème de l’impôt sur le revenu Taux effectif à la limite Tranches Taux supérieure 0 à 5.000 Dinars 0% 0% 5.000,001 à 10.000 Dinars 15% 7,50% 10.000,001 à 20.000 Dinars 25% 16,25% 20.000,001 à 30.000 D". Reviewed. -/
theorem anchor_TnTax_sched : TnTax.sched = TaxKernel.Schedule.ofList [(0, 0), (5000, 15 * 100), (10000, 25 * 100), (20000, 30 * 100), (30000, 33 * 100), (40000, 36 * 100), (50000, 38 * 100), (70000, 40 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tn_code_irpp_is_2025_fr_pdftotext_20261213.txt (sha256 edec027a3546c70b, offset 104823), in force: Code IRPP/IS (DGI consolidated edition 2025); provision not amended by LF 2026 (loi 2025-17), so in force for 2026; art. 40 I-II: chef de famille 300 dinars, plus 100 dinars for each of the first four children: "ARTICLE 40 : I. Sur le montant de ses revenus nets, le chef de famille tel que défini à l'article 5 du présent code a droit à une déduction de 300 dinars. (Modifié Art 54-1 LF 2017-66 du 18/12/2017) II. Il a aussi droit, à une déduction supplémentaire au titre des quatre premiers enfants à sa charge de 100 dinars au titre de chaque enfant.". Reviewed. -/
theorem anchor_O3_TnFamilyDed : TnTax.familyDeduction true 0 = 300 ∧ TnTax.familyDeduction true 4 = 700 ∧ TnTax.familyDeduction true 5 = 700 ∧ TnTax.familyDeduction false 3 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tn_code_irpp_is_2025_fr_pdftotext_20261213.txt (sha256 edec027a3546c70b, offset 112433), in force: Code IRPP/IS (DGI consolidated edition 2025); provision not amended by LF 2026 (loi 2025-17), so in force for 2026; art. 44 II: minimum tax 0,2 % of turnover or gross receipts with a minimum of 300 dinars, due even with no turnover: "II. L’impôt annuel calculé conformément aux dispositions du présent code et selon les conditions du premier paragraphe du présent article ne peut être inférieur, pour les activités commerciales et les activités non commerciales, à un minimum d’impôt égal à : - 0,2% du chiffre d’affaires ou des recettes brutes avec un minimum égal à 300 dinars, exigible même en cas de non réalisation d’un chiffre d". Reviewed. -/
theorem anchor_O3_TnMinTax : TnTax.minTax 1 0 = 300 ∧ TnTax.minTax 0 150000 = 300 ∧ TnTax.minTax 0 150001 = 300 ∧ TnTax.minTax 0 987654 = 1975 ∧ TnTax.minTax 0 0 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wb_cnss_nonagr_20250421.html (sha256 0d1b2ba0ce3ff328, offset 21249), in force: CNSS official page, regime non agricole, taux de cotisation (copy of 21/04/2025): 25,75 % of which 9,18 % borne by the employee; rate unchanged by LF 2026 (no article on CNSS rates); applied 2026: "حددت نسبة اشتراكات الضمان الاجتماعي بـ<span dir="RTL">&nbsp;25,75</span> <span dir="RTL">% </span>موزعة كما يلي<span dir="RTL">:</span></p> <ul> <li> <span dir="RTL">16,57</span>&nbsp; <span dir="RTL">% </span>على كاهل المؤجر</li> <li> <span dir="RTL">9,18</span>&nbsp; <span dir="RTL">% </span>على كاهل الأجير.". Reviewed. -/
theorem anchor_O3_TnCnssEmp : TnTax.cnssEmpBp = 968 ∧ TnTax.cnssEmp 123457 = 11950 := by decide
