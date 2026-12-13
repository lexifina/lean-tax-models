import CyGlobal.Social
import CyGlobal.Y2026.Families
import CyGlobal.Y2026.Gratuity
import CyGlobal.Y2026.Pit.Basic
import CyGlobal.Y2026.Pit.Params
import CyGlobal.Y2026.Req77HomeLoan14B
import CyGlobal.Y2026.Req81Ev14B

/-!
# CyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 141154), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 24 (α): ITL Second Schedule para (1)(γ), from tax year 2026: 0 % to 22 000, 20 % to 32 000, 25 % to 42 000, 30 % to 72 000, 35 % above (EUR): "«(γ) Από το φορολογικό έτος 2026 και μετέπειτα: Φορολογητέο Φορολογικός Εισόδημα Συντελεστής Για κάθε ευρώ μέχρι €22.000 0% Για κάθε ευρώ πάνω από €22.000 μέχρι €32.000 20% Για κάθε ευρώ πάνω από €32.000 μέχρι €42.000 25% Για κάθε ευρώ πάνω από €42.000 μέχρι €72.000 30% Για κάθε ευρώ πάνω από €72.000 35%»". Reviewed. -/
theorem anchor_CYTax26_scale2026 : CYTax26.scale2026 = TaxKernel.Schedule.ofList [(0, 0), (22000 * 100, 20 * 100), (32000 * 100, 25 * 100), (42000 * 100, 30 * 100), (72000 * 100, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 123762), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) (β) up to 2 000 EUR a spouse / partner / single person for interest on a performing main-home loan or main-home rent: "έως δύο χιλιάδες ευρώ (€2.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο αναφορικά με- (i) δαπάνη για τόκους". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req77HomeLoan14B_capCents : CyGlobal.Y2026.Req77HomeLoan14B.capCents = 2000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 123222), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (γ) single person: family income up to 40 000 EUR: "τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req77HomeLoan14B_limitSingleCents : CyGlobal.Y2026.Req77HomeLoan14B.limitSingleCents = 40000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122527), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (α)-(β)(i) no children or up to two children: 100 000 EUR: "τις εκατόν χιλιάδες ευρώ (€100.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι μέχρι δύο (2)". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req77HomeLoan14B_limit0to2Cents : CyGlobal.Y2026.Req77HomeLoan14B.limit0to2Cents = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122661), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (β)(ii) three or four children: 150 000 EUR: "τις εκατό πενήντα χιλιάδες ευρώ (€150.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι τρία (3) ή τέσσερα (4)". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req77HomeLoan14B_limit3to4Cents : CyGlobal.Y2026.Req77HomeLoan14B.limit3to4Cents = 150000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122812), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (β)(iii) five or more children: 200 000 EUR: "τις διακόσιες χιλιάδες ευρώ (€200.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι πέντε (5) ή περισσότερα". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req77HomeLoan14B_limit5plusCents : CyGlobal.Y2026.Req77HomeLoan14B.limit5plusCents = 200000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 124997), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) (γ) up to 1 000 EUR a spouse / partner / single person for energy-efficiency, renewable / battery and electric-vehicle capital spending: "έως χίλια ευρώ (€1.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο αναφορικά με-". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req81Ev14B_capCents : CyGlobal.Y2026.Req81Ev14B.capCents = 1000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 123222), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (γ) single person: family income up to 40 000 EUR: "τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req81Ev14B_limitSingleCents : CyGlobal.Y2026.Req81Ev14B.limitSingleCents = 40000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122527), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (α)-(β)(i) no children or up to two children: 100 000 EUR: "τις εκατόν χιλιάδες ευρώ (€100.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι μέχρι δύο (2)". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req81Ev14B_limit0to2Cents : CyGlobal.Y2026.Req81Ev14B.limit0to2Cents = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122661), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (β)(ii) three or four children: 150 000 EUR: "τις εκατό πενήντα χιλιάδες ευρώ (€150.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι τρία (3) ή τέσσερα (4)". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req81Ev14B_limit3to4Cents : CyGlobal.Y2026.Req81Ev14B.limit3to4Cents = 150000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 122812), in force: Ν. 244(Ι)/2025, Income Tax (Amending) (No. 4) Law 2025, Official Gazette No. 5070 of 31.12.2025, art. 10: new ITL art. 14Β(1) family-income ceilings (β)(iii) five or more children: 200 000 EUR: "τις διακόσιες χιλιάδες ευρώ (€200.000) σε περίπτωση που τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους είναι πέντε (5) ή περισσότερα". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Req81Ev14B_limit5plusCents : CyGlobal.Y2026.Req81Ev14B.limit5plusCents = 200000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 16500), in force: Ν. 242(Ι)/2025, Capital Gains Tax (Amending) (No. 3) Law 2025, art. 3 (α)(i), Official Gazette No. 5070 of 31.12.2025: CGT Law s. 5 (1) general exemption 30 000 EUR (model in whole euros): "(i) Με την αντικατάσταση της φράσης «δέκα χιλιάδων λιρών» (τρίτη και τέταρτη γραμμή) με τη φράση «τριάντα χιλιάδων ευρώ (€30.000)»". Reviewed. -/
theorem anchor_CyGlobal_Y2026_cgtGeneral26 : CyGlobal.Y2026.cgtGeneral26 = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 16819), in force: Ν. 242(Ι)/2025 art. 3 (β)(i), Official Gazette No. 5070 of 31.12.2025: CGT Law s. 5 (2) main-residence exemption 150 000 EUR (model in whole euros): "(i) Με την αντικατάσταση της φράσης «πενήντα χιλιάδων λιρών» (έκτη και έβδομη γραμμή) με τη φράση «εκατόν πενήντα χιλιάδων ευρώ (€150.000)»". Reviewed. -/
theorem anchor_CyGlobal_Y2026_cgtMainHome26 : CyGlobal.Y2026.cgtMainHome26 = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 141466), in force: Ν. 244(Ι)/2025 art. 24 (β), in force 1.1.2026 (art. 25), Official Gazette No. 5070 of 31.12.2025: ITL Second Schedule para (2), company rate 15 % (was 12,5 %): "με την αντικατάσταση στην παράγραφο (2), της φράσης «δώδεκα και μισό» και του ποσοστού «12,5%» με τη λέξη «δεκαπέντε» και το ποσοστό «15%», αντίστοιχα·". Reviewed. -/
theorem anchor_CyGlobal_Y2026_eft26 : CyGlobal.Y2026.eft26.sched = TaxKernel.Schedule.flat (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cy_n121_2022_art2_gl_20261212.md (sha256 0d6c3fc51d261c54, offset 358), in force: Ν. 121(Ι)/2022 art. 2 (Gazette No. 4905, 26.07.2022, mof.gov.cy copy; Global law cyprus-law@69fe1dd; law/cy_n121_2022_art2_gl_20261212.md + ARCHIVE_INDEX) inserting ITL art. 8 (21Α) and (23Α); the amounts are unchanged in the cylaw consolidation as of 2025-11-09 (law/itl_118_2002_as_of_2025-11-09.txt) and Ν. 244(Ι)/2025 art. 4 (law/2025_1_244.txt) amends art. 8 (9), (11), (16), (19), (20) only, so in force for 2026: (21Α) 20 % or €8.550, whichever is less: "«(21Α) τo είκοσι τοις εκατόν (20%) της αμοιβής από πρώτη εργοδότηση στη Δημοκρατία ή ποσό ύψους οκτώ χιλιάδων πεντακοσίων πενήντα ευρώ (€8.550)". Reviewed. -/
theorem anchor_CYTax26_ex21ACap_a22 : CYTax26.ex21ACap = 8550 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cy_n121_2022_art2_gl_20261212.md (sha256 0d6c3fc51d261c54, offset 1757), in force: Ν. 121(Ι)/2022 art. 2 (Gazette No. 4905, 26.07.2022, mof.gov.cy copy; Global law cyprus-law@69fe1dd; law/cy_n121_2022_art2_gl_20261212.md + ARCHIVE_INDEX) inserting ITL art. 8 (21Α) and (23Α); the amounts are unchanged in the cylaw consolidation as of 2025-11-09 (law/itl_118_2002_as_of_2025-11-09.txt) and Ν. 244(Ι)/2025 art. 4 (law/2025_1_244.txt) amends art. 8 (9), (11), (16), (19), (20) only, so in force for 2026: (23Α) 50 % of the remuneration: "«(23Α) τo πενήντα τοις εκατόν (50%) της αμοιβής". Reviewed. -/
theorem anchor_CYTax26_ex23ARate_a22 : CYTax26.ex23ARate = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cy_n121_2022_art2_gl_20261212.md (sha256 0d6c3fc51d261c54, offset 2281), in force: Ν. 121(Ι)/2022 art. 2 (Gazette No. 4905, 26.07.2022, mof.gov.cy copy; Global law cyprus-law@69fe1dd; law/cy_n121_2022_art2_gl_20261212.md + ARCHIVE_INDEX) inserting ITL art. 8 (21Α) and (23Α); the amounts are unchanged in the cylaw consolidation as of 2025-11-09 (law/itl_118_2002_as_of_2025-11-09.txt) and Ν. 244(Ι)/2025 art. 4 (law/2025_1_244.txt) amends art. 8 (9), (11), (16), (19), (20) only, so in force for 2026: (23Α) proviso (ii) remuneration above €55.000: "(ii) η απαλλαγή χορηγείται για οποιοδήποτε έτος στο οποίο η αμοιβή από εργοδότηση στη Δημοκρατία υπερβαίνει τις πενήντα πέντε χιλιάδες ευρώ (€55.000)". Reviewed. -/
theorem anchor_CYTax26_ex23AThreshold_a22 : CYTax26.ex23AThreshold = 55000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): column (1) up to €19.500, (2) to €39.000, (3) to €49.000, (4) to €59.000: "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι ". Reviewed. -/
theorem anchor_CYTax26_cbCol1_a22 : CYTax26.cbCol1 = 19500 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table A column limits: "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι ". Reviewed. -/
theorem anchor_CYTax26_cbCol2_a22 : CYTax26.cbCol2 = 39000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table A column limits: "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι ". Reviewed. -/
theorem anchor_CYTax26_cbCol3_a22 : CYTax26.cbCol3 = 49000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table A column limits: "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι ". Reviewed. -/
theorem anchor_CYTax26_cbCol4_a22 : CYTax26.cbCol4 = 59000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4719), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table A annual amounts per dependent child, rows 1, 2, 3, 4+ children: "Ένα (1) τέκνο € 588 € 526 € 470 €0 Δύο (2) τέκνα € 705 € 643 € 470 € 427 Τρία (3) τέκνα € 1.293 € 1.231 € 940 € 854 Τέσσερα (4) ή € 2.073 € 1.887 € 1.559 € 1.404". Reviewed. -/
theorem anchor_CYTax26_cbTableStatute_a22 : CYTax26.cbTableStatute = [[588, 526, 470, 0], [705, 643, 470, 427], [1293, 1231, 940, 854], [2073, 1887, 1559, 1404]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 5559), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table B bands €0 - €39.000 and €39.000,01 - €49.000: "Πίνακας Β Επίδομα μονογονεϊκής οικογένειας Οικογενειακό εισόδημα Μηνιαίο επίδοµα για κάθε εξαρτώμενο τέκνο €0 - €39.000,00 € 212 €39.000,01 - €49.000,00 € 189". Reviewed. -/
theorem anchor_CYTax26_spLimitLow_a22 : CYTax26.spLimitLow = 39000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 5559), in force: Ν. 98(Ι)/2024 art. 4(α), (δ) (Gazette Αρ. 5006, 26.7.2024; law/gaz_2024_1_098.txt), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024; Ν. 46(Ι)/2025 (law/gaz_2025_1_046.txt) changes the para 2-4 limits only; no CBL amendment in the 31.12.2025 reform Gazette 5070 (Ν. 239-247(Ι)/2025, law/gazette5070_20251231_p1m1.txt) nor among the 2025-2026 laws of Global law cyprus-law@69fe1dd, so in force for 2026 (as A19 accepted for CYTax 2025): Table B upper band €49.000: "Πίνακας Β Επίδομα μονογονεϊκής οικογένειας Οικογενειακό εισόδημα Μηνιαίο επίδοµα για κάθε εξαρτώμενο τέκνο €0 - €39.000,00 € 212 €39.000,01 - €49.000,00 € 189". Reviewed. -/
theorem anchor_CYTax26_spLimitHigh_a22 : CYTax26.spLimitHigh = 49000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2025_1_046.txt (sha256 51dffdfc13205168, offset 2034), in force: Ν. 46(Ι)/2025 art. 3(α)(ii) and (γ) (Gazette Αρ. 5034, 14.4.2025; law/gaz_2025_1_046.txt), CBL Schedule para 2(γ)-(δ), in force from 1.1.2025, unchanged for 2026 (no CBL amendment in Gazette 5070 or cyprus-law 2025-2026); 49 000 / 59 000 for one / two children are the Table A column limits of 98(Ι)/2024; no limit for 5+ is the model sentinel: "«(γ) Τις εξήντα τέσσερις χιλιάδες ευρώ (€64.000), όταν η οικογένεια έχει τρία (3) εξαρτώμενα τέκνα, (δ) Τις εξήντα εννέα χιλιάδες ευρώ (€69.000), όταν η οικογένεια έχει τέσσερα (4) εξαρτώμενα τέκνα: Νοείται ότι για οικογένειες με πέντε (5) ή περισσότερα εξαρτώμενα τέκνα δεν ισχύει οιοδήποτε ανώτατο εισοδηματικό όριο". Reviewed. -/
theorem anchor_CYTax26_cbLimit_a22 : CYTax26.cbLimit 1 = 49000 * 100 ∧ CYTax26.cbLimit 2 = 59000 * 100 ∧ CYTax26.cbLimit 3 = 64000 * 100 ∧ CYTax26.cbLimit 4 = 69000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 147443), in force: Ν. 245(Ι)/2025 (Gazette 5070, 31.12.2025), SDC Law art. 3(1)(α) as replaced, from 1.1.2026; proviso (ii) 17 % on pre-2026 profits: "(α) Κάθε άτομο που είναι κάτοικος στη Δημοκρατία, σε ποσοστό πέντε τοις εκατό (5%)". Reviewed. -/
theorem anchor_CYTax26_sdcDividend26 : CYTax26.sdcDividend26 = 5 * 100 ∧ CYTax26.sdcDividend = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 123328), in force: Ν. 244(Ι)/2025 art. 10 (Gazette 5070, 31.12.2025), new ITL art. 14Β(1), from tax year 2026; limits (β)(i)-(iii) €100.000/€150.000/€200.000: "(α) σε κάθε γονέα χίλια ευρώ (€1.000) για το πρώτο, χίλια διακόσια πενήντα ευρώ (€1.250) για το δεύτερο και χίλια πεντακόσια ευρώ (€1.500)". Reviewed. -/
theorem anchor_CYTax26_kd14B : CYTax26.kdFirst = 1000 * 100 ∧ CYTax26.kdSecond = 1250 * 100 ∧ CYTax26.kdThirdPlus = 1500 * 100 ∧ CYTax26.kdLimit0to2 = 100000 * 100 ∧ CYTax26.kdLimit3to4 = 150000 * 100 ∧ CYTax26.kdLimit5plus = 200000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sid_ceiling_2026_20261212.txt (sha256 04c3e3838f32795f, offset 2678), in force: SID notice to employers, December 2025 (mlsi.gov.cy), SIL 59(I)/2010 art. 20 decree, from 1.1.2026; annual = 12 months: "(β) Ανώτατο όριο για μηνιαίους εργοδοτούμενους : €5.742 από 1/1/2026". Reviewed. -/
theorem anchor_CYTax26_siEmployeeCeiling26 : CYTax26.siEmployeeCeiling26 = 12 * (5742 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sid_ceiling_2026_20261212.txt (sha256 04c3e3838f32795f, offset 2606), in force: SID notice to employers, December 2025 (mlsi.gov.cy), from 5.1.2026; annual = 52 contribution weeks: "(α) Ανώτατο όριο για εβδομαδιαίους εργοδοτούμενους: €1.325 από 5/1/2026". Reviewed. -/
theorem anchor_CYTax26_siSelfCeilingFor_2026 : CYTax26.siSelfCeilingFor 2026 = 52 * (1325 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/govcy_si_rates_2024_20261212.txt (sha256 687824e81f6148e6, offset 656), in force: Social Insurance Services announcement (gov.cy, 27.11.2023), rates from 1.1.2024 until 31.12.2028 (SIL art. 5(1)(στ)); in force 2026: "22,8% από το οποίο 8,8% καταβάλλεται από τον μισθωτό, 8,8% από τον εργοδότη". Reviewed. -/
theorem anchor_CYTax26_siEmployeeRateFor_2026 : CYTax26.siEmployeeRateFor 2026 false = 880 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/govcy_si_rates_2024_20261212.txt (sha256 687824e81f6148e6, offset 806), in force: Social Insurance Services announcement (gov.cy, 27.11.2023), rates from 1.1.2024 (SIL art. 12(ζ)); in force 2026: "21,8% από το οποίο 16,6% καταβάλλεται από τον αυτοτελώς εργαζόμενο". Reviewed. -/
theorem anchor_CYTax26_siSelfRateFor_2026 : CYTax26.siSelfRateFor 2026 false = 1660 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gazette5070_20251231_p1m1.txt (sha256 75a27b1124cfd74a, offset 134240), in force: Ν. 244(Ι)/2025 (Gazette 5070, 31.12.2025), new ITL art. 20ΣΤ(1), from tax year 2026; model unit is whole euros here: "το οποίο υπερβαίνει τις διακόσιες χιλιάδες ευρώ (€200.000), υπόκειται σε φορολογία με συντελεστή ύψους είκοσι τοις εκατό (20%)". Reviewed. -/
theorem anchor_CyGlobal_Y2026_Gratuity_threshold : CyGlobal.Y2026.Gratuity.threshold = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bic_si_contrib_20261213.txt (sha256 8d8690e9cb0dd36e, offset 1982), in force: Official Republic portal businessincyprus.gov.cy (modified 2024-08-12, fetched 13 Dec 2026): rates from 1.1.2024; SIL 59(I)/2010 art. 5(1)(στ) next step only from 2029, so in force 2026. Conditions: employee wages: modelled; ceiling for SI/redundancy/HRDA: modelled; cohesion uncapped: modelled; public-sector exemptions: not modelled.: "το 8,8% καταβάλλεται από τον μισθωτό, το 8,8% από τον εργοδότη". Reviewed.B. -/
-- provenance: statute (portal "8,8% από τον εργοδότη" = 880 bp)
theorem anchor_CyGlobal_employerSiRate_o5b : CyGlobal.employerSiRate = 880 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bic_si_contrib_20261213.txt (sha256 8d8690e9cb0dd36e, offset 3174), in force: Official Republic portal businessincyprus.gov.cy (modified 2024-08-12, fetched 13 Dec 2026): rates from 1.1.2024; SIL 59(I)/2010 art. 5(1)(στ) next step only from 2029, so in force 2026. Conditions: employee wages: modelled; ceiling for SI/redundancy/HRDA: modelled; cohesion uncapped: modelled; public-sector exemptions: not modelled.: "ποσοστό 1,2% στο Ταμείο Πλεονάζοντος Προσωπικού". Reviewed.B. -/
-- provenance: statute (portal "1,2%" = 120 bp)
theorem anchor_CyGlobal_redundancyFundRate_o5b : CyGlobal.redundancyFundRate = 120 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bic_si_contrib_20261213.txt (sha256 8d8690e9cb0dd36e, offset 3223), in force: Official Republic portal businessincyprus.gov.cy (modified 2024-08-12, fetched 13 Dec 2026): rates from 1.1.2024; SIL 59(I)/2010 art. 5(1)(στ) next step only from 2029, so in force 2026. Conditions: employee wages: modelled; ceiling for SI/redundancy/HRDA: modelled; cohesion uncapped: modelled; public-sector exemptions: not modelled.: "0,5% στο Ταμείο Ανάπτυξης Ανθρώπινου Δυναμικού". Reviewed.B. -/
-- provenance: statute (portal "0,5%" = 50 bp)
theorem anchor_CyGlobal_hrdaFeeRate_o5b : CyGlobal.hrdaFeeRate = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bic_si_contrib_20261213.txt (sha256 8d8690e9cb0dd36e, offset 3274), in force: Official Republic portal businessincyprus.gov.cy (modified 2024-08-12, fetched 13 Dec 2026): rates from 1.1.2024; SIL 59(I)/2010 art. 5(1)(στ) next step only from 2029, so in force 2026. Conditions: employee wages: modelled; ceiling for SI/redundancy/HRDA: modelled; cohesion uncapped: modelled; public-sector exemptions: not modelled.: "2% στο Ταμείο Κοινωνικής Συνοχής". Reviewed.B. -/
-- provenance: statute (portal "2%" = 200 bp)
theorem anchor_CyGlobal_cohesionFundRate_o5b : CyGlobal.cohesionFundRate = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 40726), in force: GHS Law 89(I)/2001 art. 19(1)(β), CyLaw consolidation of 19 Nov 2026 (amendments to 61(I)/2026), in force 2026.: "κάθε εργοδότης σε ποσοστό 2,90%". Reviewed.B. -/
-- provenance: statute (GHS Law 89(I)/2001 art. 19(1)(β) "2,90%" = 290 bp)
theorem anchor_CyGlobal_employerGesyRate_o5b : CyGlobal.employerGesyRate = 290 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sil_59_2010_cylaw_as_of_20250912.txt (sha256 f8a464bfd6a56021, offset 15410), in force: SIL 59(I)/2010 art. 2, CyLaw as of 12 Sep 2025; no 2025-26 amendment of pensionable age found. Art. 16 extension to 68: not modelled (flagged unsupported).: "εξήντα πέντε (65) ετών". Reviewed.B. -/
-- provenance: statute (SIL 59(I)/2010 art. 2 "εξήντα πέντε (65) ετών")
theorem anchor_CyGlobal_siPensionableAge_o5b : CyGlobal.siPensionableAge = 65 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bic_si_contrib_20261213.txt (sha256 8d8690e9cb0dd36e, offset 3174), in force: Official Republic portal businessincyprus.gov.cy (modified 2024-08-12, fetched 13 Dec 2026): rates from 1.1.2024; SIL 59(I)/2010 art. 5(1)(στ) next step only from 2029, so in force 2026. Conditions: employee wages: modelled; ceiling for SI/redundancy/HRDA: modelled; cohesion uncapped: modelled; public-sector exemptions: not modelled.: "ποσοστό 1,2% στο Ταμείο Πλεονάζοντος Προσωπικού, 0,5% στο Ταμείο Ανάπτυξης Ανθρώπινου Δυναμικού και 2% στο Ταμείο Κοινωνικής Συνοχής". Reviewed.B. -/
-- provenance: statute (rates lifted to named anchored defs; exact-value #guards in Social.lean at wages 81 237)
theorem anchor_CyGlobal_employerContributions_o5b : CyGlobal.employerSiRate = 880 ∧ CyGlobal.employerGesyRate = 290 ∧ CyGlobal.redundancyFundRate = 120 ∧ CyGlobal.hrdaFeeRate = 50 ∧ CyGlobal.cohesionFundRate = 200 := by decide
