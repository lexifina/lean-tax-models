import GrGlobal.Capital
import GrGlobal.Consumption
import GrGlobal.Corporate
import GrGlobal.HouseholdConcepts
import GrGlobal.Property
import GrGlobal.Wealth
import GrGlobal.Y2026.Pit.Params

/-!
# GrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_n5246_2025_20261211.raw.txt (sha256 fffc20ec143c788f, offset 8291), in force: ν. 5246/2025 (ΦΕΚ Α' 198/11.11.2025, api.et.gr), art. 3 replacing ΚΦΕ art. 15 par. 1 from the tax year 2026 (α): "0-10.000 9% 10.000,01-20.000 20% 20.000,01-30.000 26% 30.000,01-40.000 34% 40.000,01-60.000 39% >60.000 44%". Reviewed. -/
theorem anchor_GRTax26_scale2026base : GRTax26.scale2026base = [(0, 900), (1000000, 2000), (2000000, 2600), (3000000, 3400), (4000000, 3900), (6000000, 4400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_n5246_2025_20261211.raw.txt (sha256 fffc20ec143c788f, offset 8701), in force: ν. 5246/2025 (ΦΕΚ Α' 198/11.11.2025, api.et.gr), art. 3 replacing ΚΦΕ art. 15 par. 1 from the tax year 2026 (β)-(γ); tax on 20 000 EUR at age 40: "βα) δεκαοκτώ τοις εκατό (18%) για φορολογούμενους με ένα (1) εξαρτώμενο τέκνο, ββ) δεκαέξι τοις εκατό (16%) για φορολογούμενους με δύο (2) εξαρτώμενα τέκνα και βγ) εννέα τοις εκατό (9%) για φορολογούμενους με τρία (3) εξαρτώμενα τέκνα. γ) Ο φορολογικός συντελεστής των δύο πρώτων κλιμακίων της περ. α) για φορολογούμενους με τέσσερα (4) ή περισσότερα εξαρτώμενα τέκνα είναι μηδέν (0).". Reviewed. -/
theorem anchor_GRTax26_scale2026_children : (GRTax26.scale2026 0 40).tax TaxKernel.Rule.unitHalfUp 2000000 = 290000 ∧ (GRTax26.scale2026 1 40).tax TaxKernel.Rule.unitHalfUp 2000000 = 270000 ∧ (GRTax26.scale2026 2 40).tax TaxKernel.Rule.unitHalfUp 2000000 = 250000 ∧ (GRTax26.scale2026 3 40).tax TaxKernel.Rule.unitHalfUp 2000000 = 180000 ∧ (GRTax26.scale2026 4 40).tax TaxKernel.Rule.unitHalfUp 2000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_b1759_2026_minwage_20261211.txt (sha256 30ca1a836efdb979, offset 8075), in force: ΦΕΚ Β' 1759/27.03.2026 (Υπουργική απόφαση 8934, blob.core fek/02/2026/20260201759.pdf; SHA = the model's), from 1.4.2026: "α) Για τους υπαλλήλους ο κατώτατος μισθός ορίζεται στα εννιακόσια είκοσι ευρώ (920,00 €)". Reviewed. -/
theorem anchor_GRTax26_publishedMinWageMonthly_2026 : GRTax26.publishedMinWageMonthly 2026 = some 920 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_b318_2026_efka_ceiling_20261211.txt (sha256 a2b37bdafdabddf7, offset 4186), in force: ΦΕΚ Β' 318/2026 (ν. 4387/2016 art. 38 par. 2 ceiling from 1.1.2026, blob.core fek/02/2026/20260200318.pdf): "για τον υπολογισμό της μηνιαίας ασφαλιστικής εισφοράς των μισθωτών και των εργοδοτών προσαυξάνεται κατά 2,5 % και διαμορφώνεται στο ποσό των 7.761,94 ευρώ". Reviewed. -/
theorem anchor_GRTax26_monthlyCeilingFor_2026 : GRTax26.monthlyCeilingFor 2026 = 776194 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_n5045_2023_20261211.raw.txt (sha256 4e408a781bb5d2cd, offset 101886), in force: ν. 5045/2023 (ΦΕΚ Α' 136/29.7.2023, api.et.gr) art. 43 replacing ΚΦΕ art. 16 par. 1, from the tax year 2024; not amended by ν. 5246/2025 (checked): "Ο φόρος που προκύπτει κατά την εφαρμογή του άρθρου 15 μειώνεται κατά το ποσό των επτακοσίων εβδομήντα επτά (777) ευρώ για τον φορολογούμενο χωρίς εξαρτώμενα τέκνα, όπως αυτά ορίζονται στο άρθρο 11. Η μείωση του φόρου ανέρχεται σε εννιακόσια (900) ευρώ για τον φορολογούμενο με ένα (1) εξαρτώμενο τέκνο, σε χίλια εκατόν είκοσι (1.120) ευρώ για δύο (2) εξαρτώμενα τέκνα, σε χίλια τριακόσια σαράντα (1.3". Reviewed. -/
theorem anchor_GRTax26_credit2024 : GRTax26.credit2024 0 = 77700 ∧ GRTax26.credit2024 1 = 90000 ∧ GRTax26.credit2024 2 = 112000 ∧ GRTax26.credit2024 3 = 134000 ∧ GRTax26.credit2024 4 = 158000 ∧ GRTax26.credit2024 5 = 178000 ∧ GRTax26.credit2024 6 = 200000 ∧ GRTax26.credit2024 7 = 222000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_n5144_2024_20261211.raw.txt (sha256 55a3bc58f0de7d06, offset 92794), in force: Κώδικας ΦΠΑ ν. 5144/2024 (FEK as enacted, api.et.gr); no 2026 consolidation reachable (aade.gr refuses scripted fetches), no later amendment of these provisions known; άρθρο 26 παρ. 1: "Άρθρο 26 Συντελεστές - Υπολογισμός του φόρου 1. Ο συντελεστής του ΦΠΑ ορίζεται σε είκοσι τέσσερα τοις εκατό (24%) στη φορολογητέα αξία. Για τα αγαθά και τις υπηρεσίες που περιλαμβάνονται στο Παράρτημα III του παρόντος Κώδικα, ο συντελεστής του φόρου ορίζεται σε δεκατρία τοις εκατό (13%). Για τα αγαθά και τις υπηρεσίες για τα οποία υπάρχει ειδική πρόβλεψη στο Παράρτημα III του παρόντος Κώδικα, ο συ". Reviewed. -/
theorem anchor_GrGlobal_Consumption_vat_rates : GrGlobal.Consumption.vat.standard = 2400 ∧ GrGlobal.Consumption.vat.reduced = 1300 ∧ GrGlobal.Consumption.vat.superReduced = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fek_n5144_2024_20261211.raw.txt (sha256 55a3bc58f0de7d06, offset 195858), in force: Κώδικας ΦΠΑ ν. 5144/2024 (FEK as enacted, api.et.gr); no 2026 consolidation reachable (aade.gr refuses scripted fetches), no later amendment of these provisions known; άρθρο 44 παρ. 1: "χωρίς τον ΦΠΑ, αξίας μέχρι δέκα χιλιάδες (10.000) ευρώ". Reviewed. -/
theorem anchor_GrGlobal_Consumption_vat_threshold : GrGlobal.Consumption.vat.threshold = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art079_greece-law_81331c2e3e47.md (sha256 28d55406ae0e83e9, offset 236), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025), administrative codification as in force until 10.3.2026 (Diavgeia Ε4ΘΨΗ-Ο0Β, via Global law greece-law), art. 79 (1): inheritance scales by category; band rates derived from the printed band taxes (A: 1 500 / 150 000 = 1 %, 15 000 / 300 000 = 5 %, above 600 000 10 %; B: 3 500 / 70 000 = 5 %, 20 000 / 200 000 = 10 %, above 300 000 20 %; C: 13 200 / 66 000 = 20 %, 58 500 / 195 000 = 30 %, above 267 000 40 %), tax-free first bands 150 000 / 30 000 / 6 000: "ΚΑΤΗΓΟΡΙΑ Α' Κλιμάκια (σε ευρώ) Συντελεστής κλιμακίου (%) Φόρος κλιμακίου (σε ευρώ) Φορολογητέα περιουσία (σε ευρώ) Φόρος που αναλογεί (σε ευρώ) 150.000 - - 150.000 - 150.000 1.500 300.000 1.500 300.000 15.000 600.000 16.500 Υπερβάλλον 10 ΚΑΤΗΓΟΡΙΑ Β' Κλιμάκια (σε ευρώ) Συντελεστής κλιμακίου (%) Φόρος κλιμακίου (σε ευρώ) Φορολογητέα περιουσία (σε ευρώ) Φόρος που αναλογεί (σε ευρώ) 30.000 - - 30.00". Reviewed. -/
theorem anchor_GrGlobal_Wealth_p6grKlir_2026 : (GrGlobal.Wealth.p6grKlir.classes.map (·.allowance)) = [150000, 30000, 6000] ∧ (GrGlobal.Wealth.p6grKlir.classes.map (·.sched)) = [TaxKernel.Schedule.ofList [(0, 1500 * 10000 / 150000), (150000, 15000 * 10000 / 300000), (600000 - 150000, 10 * 100)], TaxKernel.Schedule.ofList [(0, 3500 * 10000 / 70000), (70000, 20000 * 10000 / 200000), (300000 - 30000, 20 * 100)], TaxKernel.Schedule.ofList [(0, 13200 * 10000 / 66000), (66000, 58500 * 10000 / 195000), (267000 - 6000, 40 * 100)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art098_greece-law_81331c2e3e47.md (sha256 c9249b262032c506, offset 792), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025), administrative codification as in force until 10.3.2026 (Diavgeia Ε4ΘΨΗ-Ο0Β, via Global law greece-law), art. 98 (1): gifts and parental gifts to category A at 10 % after a one-off 800 000 € allowance: "Ειδικά η γονική παροχή ή η δωρεά προς τα πρόσωπα που υπάγονται στην Α' κατηγορία της παρ. 1 του άρθρου 78 οποιουδήποτε περιουσιακού στοιχείου, καθώς και η γονική παροχή ή η δωρεά χρηματικών ποσών προς τα ως άνω πρόσωπα, η οποία διενεργείται με μεταφορά χρημάτων μέσω χρηματοπιστωτικών ιδρυμάτων, υπόκεινται σε φόρο, ο οποίος υπολογίζεται με συντελεστή δέκα τοις εκατό (10%), μετά την αφαίρεση εφάπαξ ". Reviewed. -/
theorem anchor_GrGlobal_Wealth_groupAHomeGift_2026 : (GrGlobal.Wealth.groupAHomeGift.classes.map (·.allowance)) = [800000] ∧ (GrGlobal.Wealth.groupAHomeGift.classes.map (·.sched)) = [TaxKernel.Schedule.flat (10 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art098_greece-law_81331c2e3e47.md (sha256 c9249b262032c506, offset 1706), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025), administrative codification as in force until 10.3.2026 (Diavgeia Ε4ΘΨΗ-Ο0Β, via Global law greece-law), art. 98 (2): cash gifts to category C beneficiaries taxed separately at 40 %: "με συντελεστή σαράντα τοις εκατό (40%), για δικαιούχους που υπάγονται στη Γ' κατηγορία". Reviewed. -/
theorem anchor_GrGlobal_Wealth_categoryCCashGift_2026 : (GrGlobal.Wealth.categoryCCashGift.classes.map (·.allowance)) = [0] ∧ (GrGlobal.Wealth.categoryCCashGift.classes.map (·.sched)) = [TaxKernel.Schedule.flat (40 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art027_greece-law_81331c2e3e47.md (sha256 d3e659399d849804, offset 35), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025), administrative codification as in force until 10.3.2026 (Diavgeia Ε4ΘΨΗ-Ο0Β, via Global law greece-law), art. 27 (1): transfer tax 3 % of the taxable value; (5): additional 3 % of the tax for the municipalities, so 3,09 % in all: "1. Ο φόρος μεταβίβασης της κυριότητας του ακινήτου ή του εμπράγματου δικαιώματος επί ακινήτου υπολογίζεται σε τρία τοις εκατό (3%) επί της φορολογητέας αξίας του.". Reviewed. -/
theorem anchor_GrGlobal_Property_p6fma_2026 : GrGlobal.Property.p6fma.sched = TaxKernel.Schedule.flat (300 + 300 * 3 / 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art011_v20251219_greece-law.md (sha256 c4cf66152b05df6d, offset 264), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 11 par. 1 β): "ανήλικα έως 18 ετών ή είναι ενήλικα έως 25 ετών και φοιτούν". Reviewed. -/
theorem anchor_GRTax26_dependantAgeLimit_o8 : GRTax26.dependantAgeLimit = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art011_v20251219_greece-law.md (sha256 c4cf66152b05df6d, offset 264), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 11 par. 1 β): "ανήλικα έως 18 ετών ή είναι ενήλικα έως 25 ετών και φοιτούν". Reviewed. -/
theorem anchor_GRTax26_studentAgeLimit_o8 : GRTax26.studentAgeLimit = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art040_v20251219_greece-law.md (sha256 a4895a06fab3bd92, offset 137), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 40 par. 2): "Οι τόκοι φορολογούνται με συντελεστή δεκαπέντε τοις εκατό (15%)". Reviewed. -/
theorem anchor_GRTax26_interestRate_o8 : GRTax26.interestRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art043_v20251219_greece-law.md (sha256 a7d6f94f76493a92, offset 35), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 43): "Το εισόδημα από υπεραξία μεταβίβασης κεφαλαίου φορολογείται με συντελεστή δεκαπέντε τοις εκατό (15%)". Reviewed. -/
theorem anchor_GRTax26_gainRate_o8 : GRTax26.gainRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art015_v20251219_greece-law.md (sha256 8c10636311ed4488, offset 11336), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 15 par. 6 β): "μέχρι είκοσι χιλιάδες (20.000) ευρώ δαπανών". Reviewed. -/
theorem anchor_GRTax26_cardCap_o8 : GRTax26.cardCap = 20000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art015_v20251219_greece-law.md (sha256 8c10636311ed4488, offset 11859), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 15 par. 6 β): "ηλεκτρονικά μέσα πληρωμής, πολλαπλασιαζόμενης με συντελεστή είκοσι δύο τοις εκατό (22%)". Reviewed. -/
theorem anchor_GRTax26_cardPenaltyRate_o8 : GRTax26.cardPenaltyRate = 22 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art043_v20251219_greece-law.md (sha256 a7d6f94f76493a92, offset 35), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 43; scope art. 42): "Το εισόδημα από υπεραξία μεταβίβασης κεφαλαίου φορολογείται με συντελεστή δεκαπέντε τοις εκατό (15%)". Reviewed. -/
theorem anchor_GrGlobal_Capital_p6cgSecTax_o8 : GrGlobal.Capital.p6cgSecTax 1000000 = 15 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art058_v20251219_greece-law.md (sha256 7851400ab16f8f77, offset 530), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 58 par. 1): "οδήματα του φορολογικού έτους 2021 και εφεξής ο συντελεστής του προηγούμενου εδαφίου μειώνεται σε είκοσι δύο τοις εκατό (22%)". Reviewed. -/
theorem anchor_GrGlobal_Corporate_cit_o8 : GrGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art064_v20251219_greece-law.md (sha256 76c6026116e7912f, offset 94), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 64 par. 1 α-γ; royalties: «γ) για δικαιώματα (royalties) και λοιπές πληρωμές είκοσι τοις εκατό (20%)»): "α) 398 για μερίσματα πέντε τοις εκατό (5%), β) 399 για τόκους δεκαπέντε τοις εκατό (15%)". Reviewed. -/
theorem anchor_GrGlobal_Corporate_p8wht_o8 : GrGlobal.Corporate.p8wht.rules.map (fun r => r.rateBp) = [5 * 100, 15 * 100, 20 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kfe_art013_v20251219_greece-law.md (sha256 d1498962d3d4ea95, offset 783), in force: ΚΦΕ (ν. 4172/2013) Ministry codification as in force until 9.2.2026, updated up to ν. 5264/2025 (ΦΕΚ Α΄ 239/19.12.2025) (Diavgeia Ε7ΔΠΗ-Φ32, via lexifina/greece-law); no later amendment of this provision found; in force for tax year 2026 (art. 13 par. 2 α-στ: 14.000/4 %, 14.001-17.000/20 %, 17.001-20.000/33 %, 20.001-25.000/35 %, 25.001-30.000/37 %, >30.001/20 %): "α) για ΛΤΠΦ από μηδέν (0) έως δεκατέσσερις χιλιάδες (14.000) ευρώ ως ποσοστό τέσσερα τοις εκατό (4%)". Reviewed. -/
theorem anchor_GrGlobal_HouseholdConcepts_grCarBands_o8 : GrGlobal.HouseholdConcepts.grCarBands = [(0, 4 * 100), (14000 * 100, 20 * 100), (17000 * 100, 33 * 100), (20000 * 100, 35 * 100), (25000 * 100, 37 * 100), (30000 * 100, 20 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art011_v20251219_greece-law.md (sha256 100c4a7ceb237ece, offset 16255), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025, ΦΕΚ Α΄ 130/18.7.2025) Ministry codification as in force until 10.3.2026, updated up to ν. 5264/2025 (Diavgeia Ε4ΘΨΗ-Ο0Β, via lexifina/greece-law); ΕΝ.Φ.Ι.Α. 2026 (art. 11 Ενότητα Γ par. 1; model unit euro, rate bp): "0,01-400.000 0% 400.000,01-500.000 0,20% 500.000,01-600.000 0,30% 600.000,01-700.000 0,40% 700.000,01-800.000 0,50% 800.000,01-900.000 0,60% 900.000,01-1.000.000 0,70% 1.000.000,01-2.000.000 0,90% ≥2.000.000,01 1,00%". Reviewed. -/
theorem anchor_GrGlobal_Property_p17grGamma_o8 : GrGlobal.Property.p17grGamma = TaxKernel.Schedule.ofList [(0, 0), (400000, 20), (500000, 30), (600000, 40), (700000, 50), (800000, 60), (900000, 70), (1000000, 90), (2000000, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art011_v20251219_greece-law.md (sha256 100c4a7ceb237ece, offset 19330), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025, ΦΕΚ Α΄ 130/18.7.2025) Ministry codification as in force until 10.3.2026, updated up to ν. 5264/2025 (Diavgeia Ε4ΘΨΗ-Ο0Β, via lexifina/greece-law); ΕΝ.Φ.Ι.Α. 2026 (art. 11 Ενότητα Ε par. 1-2; applies above 500.000): "α) για αξία ακίνητης περιουσίας έως και εξακόσιες πενήντα χιλιάδες (650.000) ευρώ, κατά ποσοστό πέντε τοις εκατό (5%), β) για αξία ακίνητης περιουσίας έως και οκτακόσιες χιλιάδες (800.000) ευρώ, κατά ποσοστό δέκα τοις εκατό (10%), γ) για αξία ακίνητης περιουσίας έως και ένα εκατομμύριο (1.000.000) ευρώ, κατά ποσοστό δεκαπέντε τοις εκατό (15%), δ) για αξία ακίνητης περιουσίας από ένα εκατομμύριο κα". Reviewed. -/
theorem anchor_GrGlobal_Property_p17grSurBp_o8 : GrGlobal.Property.p17grSurBp 500000 = 0 ∧ GrGlobal.Property.p17grSurBp 650000 = 5 * 100 ∧ GrGlobal.Property.p17grSurBp 800000 = 10 * 100 ∧ GrGlobal.Property.p17grSurBp 1000000 = 15 * 100 ∧ GrGlobal.Property.p17grSurBp 1000001 = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptc_art013_v20251219_greece-law.md (sha256 250cfc9d0b797dae, offset 3649), in force: Κώδικας Φορολογίας Περιουσίας (ν. 5219/2025, ΦΕΚ Α΄ 130/18.7.2025) Ministry codification as in force until 10.3.2026, updated up to ν. 5264/2025 (Diavgeia Ε4ΘΨΗ-Ο0Β, via lexifina/greece-law); ΕΝ.Φ.Ι.Α. 2026 (art. 13 par. 3 α-ε): "α) για αξία ακίνητης περιουσίας έως και εκατό χιλιάδες (100.000) ευρώ, κατά ποσοστό τριάντα τοις εκατό (30%), β) για αξία ακίνητης περιουσίας έως και εκατόν πενήντα χιλιάδες (150.000) ευρώ, κατά ποσοστό είκοσι πέντε τοις εκατό (25%), γ) για αξία ακίνητης περιουσίας έως και διακόσιες πενήντα χιλιάδες (250.000) ευρώ, κατά ποσοστό είκοσι τοις εκατό (20%), δ) για αξία ακίνητης περιουσίας έως και τριακ". Reviewed. -/
theorem anchor_GrGlobal_Property_p17grRedBp_o8 : GrGlobal.Property.p17grRedBp 100000 = 30 * 100 ∧ GrGlobal.Property.p17grRedBp 150000 = 25 * 100 ∧ GrGlobal.Property.p17grRedBp 250000 = 20 * 100 ∧ GrGlobal.Property.p17grRedBp 300000 = 15 * 100 ∧ GrGlobal.Property.p17grRedBp 400000 = 10 * 100 ∧ GrGlobal.Property.p17grRedBp 400001 = 0 := by decide
