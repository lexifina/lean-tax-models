import MeTax.Params

/-!
# MeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_pit_160-2025_clan-003_gl_20261212.md (sha256 666e00b11461862e, offset 63), in force: Zakon o porezu na dohodak fizičkih lica, član 10 as replaced by član 3 of the amending law Sl. list CG 160/2025 (in force 30.12.2025), lexifina/montenegro-law@f110fb5 (official: sluzbenilist.me/propisi/389429): tačka 1: "1) koji je ostvaren na osnovu prihoda iz člana 12 stav 2 tačka 1 ovog zakona iznosi: - 0% na iznos oporezivog dohotka do 700,00€, - 9% na iznos oporezivog dohotka od 700,01€ do 1.000,00€, - 15% na iznos oporezivog dohotka od 1.000,01€;". Reviewed. -/
theorem anchor_MeTax_monthlySchedule : MeTax.monthlySchedule = TaxKernel.Schedule.ofList [(0, 0), (700 * 100, 9 * 100), (1000 * 100, 15 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_pit_160-2025_clan-003_gl_20261212.md (sha256 666e00b11461862e, offset 299), in force: Zakon o porezu na dohodak fizičkih lica, član 10 as replaced by član 3 of the amending law Sl. list CG 160/2025 (in force 30.12.2025), lexifina/montenegro-law@f110fb5 (official: sluzbenilist.me/propisi/389429): tačka 2: "2) koji je ostavren na osnovu prihoda iz člana 12 stav 2 tačka 2 alineja 1 ovog zakona iznosi: - 0% na iznos oporezivog dohotka do 8.400,00€, - 9% na iznos oporezivog dohotka od 8.400,01€ do 12.000,00€, - 15% na iznos oporezivog dohotka od 12.000,01€;". Reviewed. -/
theorem anchor_MeTax_annualSelfSchedule : MeTax.annualSelfSchedule = TaxKernel.Schedule.ofList [(0, 0), (8400 * 100, 9 * 100), (12000 * 100, 15 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_pit_160-2025_clan-003_gl_20261212.md (sha256 666e00b11461862e, offset 551), in force: Zakon o porezu na dohodak fizičkih lica, član 10 as replaced by član 3 of the amending law Sl. list CG 160/2025 (in force 30.12.2025), lexifina/montenegro-law@f110fb5 (official: sluzbenilist.me/propisi/389429): tačka 3: "3) iznosi 15% od poreske osnovice za prihode iz člana 12 stav 2 tačka 2 al. 2 i 3 i tač. 3 do 9 ovog zakona.". Reviewed. -/
theorem anchor_MeTax_otherRate : MeTax.otherRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_334167_clan-018_20261213.md (sha256 b210a3f153189a0f, offset 242), in force: Zakon o doprinosima za obavezno socijalno osiguranje čl. 18 tačka 1 (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/334167): employee 0,5 %; no amending act changes čl. 18; in force 2026: "na teret poslodavca 0,5% i na teret osiguranika 0,5%;". Reviewed. -/
theorem anchor_MeTax_unemploymentEmployee_o3 : MeTax.unemploymentEmployee = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_373700_clan-001_20261213.md (sha256 9e42668c88144, offset 293), in force: Zakon o izmjenama Zakona o doprinosima za obavezno socijalno osiguranje (Sl. list CG 94/2024) čl. 1, replacing in čl. 15 stav 1 tačka 1 the words with "na teret poslodavca 0% i na teret osiguranika 10,0%;", applied from 1.10.2024 (čl. 3); 160/2025 (sluzbenilist.me/propisi/389470) changes only čl. 15 tačka 2's list of payers; in force 2026. Reviewed.C. -/
theorem anchor_MeTax_pensionEmployee_o3c : MeTax.pensionEmployee = 10 * 100 := by decide
