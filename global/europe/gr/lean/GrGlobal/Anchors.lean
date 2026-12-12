import GrGlobal.Consumption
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
