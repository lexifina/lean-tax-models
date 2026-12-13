import CYTax.Findings
import CYTax.Params

/-!
# CYTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 289238), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): Second Schedule para 1(β): "β) Από το φορολογικό έτος 2008 και μετέπειτα: Φορολογητέο Εισόδημα Φορολογικός Συντελεστής Για κάθε ευρώ μέχρι €19.500 0% Για κάθε ευρώ πάνω από €19.500 μέχρι €28.000 20% Για κάθε ευρώ πάνω από €28.000 μέχρι €36.300 25% Για κάθε ευρώ πάνω από €36.300 μέχρι €60.000 30% Για κάθε ευρώ πάνω από €60.000 35%". Reviewed. -/
theorem anchor_CYTax_scale2025 : CYTax.scale2025 = TaxKernel.Schedule.ofList [(0, 0 * 100), (19500 * 100, 20 * 100), (28000 * 100, 25 * 100), (36300 * 100, 30 * 100), (60000 * 100, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 49142), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 8(21Α): "(21Α) τo είκοσι τοις εκατόν (20%) της αμοιβής από πρώτη εργοδότηση στη Δημοκρατία ή ποσό ύψους οκτώ χιλιάδων πεντακοσίων πενήντα ευρώ (€8.550), οποιοδήποτε είναι το μικρότερο" -- text 20 x 100 = 2000. Reviewed. -/
theorem anchor_CYTax_ex21ARate : CYTax.ex21ARate = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 49142), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 8(21Α): "(21Α) τo είκοσι τοις εκατόν (20%) της αμοιβής από πρώτη εργοδότηση στη Δημοκρατία ή ποσό ύψους οκτώ χιλιάδων πεντακοσίων πενήντα ευρώ (€8.550), οποιοδήποτε είναι το μικρότερο" -- text 8550 x 100 = 855000. Reviewed. -/
theorem anchor_CYTax_ex21ACap : CYTax.ex21ACap = 855000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 52281), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 8(23Α): "(23Α) τo πενήντα τοις εκατόν (50%) της αμοιβής από εργοδότηση στη Δημοκρατία" -- text 50 x 100 = 5000. Reviewed. -/
theorem anchor_CYTax_ex23ARate : CYTax.ex23ARate = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 52909), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 8(23Α) proviso (ii): "(ii) η απαλλαγή χορηγείται για οποιοδήποτε έτος στο οποίο η αμοιβή από εργοδότηση στη Δημοκρατία υπερβαίνει τις πενήντα πέντε χιλιάδες ευρώ (€55.000)," -- text 55000 x 100 = 5500000. Reviewed. -/
theorem anchor_CYTax_ex23AThreshold : CYTax.ex23AThreshold = 5500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 75303), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 9(2): "(2) Στην περίπτωση εισοδήματος ατόμου από ενοικίαση κτιρίων αφαιρείται ποσοστό είκοσι τοις εκατόν (20%) από το εν λόγω ακαθάριστο εισόδημα" -- text 20 x 100 = 2000. Reviewed. -/
theorem anchor_CYTax_rentDeduction : CYTax.rentDeduction = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl_118_2002_as_of_2025-11-09.txt (sha256 0407a74e333e58b0, offset 172042), in force: ITL 118(I)/2002, CyLaw consolidation as of 9 Nov 2025 (an archived copy 20251109040059; Cyprus publishes no official consolidated text; amendments up to 47(I)/2025), the text in force in 2025 (the CYTax year; the 2026 reform 244(I)/2025 applies from 1.1.2026): art. 14 proviso (ii), "one fifth" in words: "(ii) ότι η έκπτωση αυτή, αναφορικά με ασφάλιστρα και συνεισφορές, δεν θα μπορεί να υπερβεί το ένα πέμπτο του φορολογητέου εισοδήματος τέτοιου ατόμου όπως αυτό έχει προσδιορισθεί σύμφωνα με τις διατάξεις του παρόντος Νόμου προτού αφαιρεθούν από αυτό οι εκπτώσεις που καθορίζονται στο παρόν άρθρο". Reviewed. -/
theorem anchor_CYTax_art14Cap_one_fifth : CYTax.art14CapNum = 1 ∧ CYTax.art14CapDen = 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 10322), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(α): "(α) Κάθε πρόσωπο που είναι κάτοικος στη Δημοκρατία το οποίο λαμβάνει ή λογίζεται ότι λαμβάνει οποιαδήποτε μερίσματα από εταιρεία, σε ποσοστό δεκαεφτά τοις εκατόν (17%) στο ποσό του μερίσματος" -- text 17 x 100 = 1700. Reviewed. -/
theorem anchor_CYTax_sdcDividend : CYTax.sdcDividend = 1700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 19474), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(β): "(β) κάθε πρόσωπο που είναι κάτοικος στη Δημοκρατία, το οποίο λαμβάνει ή πιστώνεται με ποσό τόκου, εκτός τόκου που εμπίπτει στις διατάξεις της παραγράφου (γ), σε ποσοστό δεκαεπτά τοις εκατόν (17%) επί του ποσού των τόκων που λαμβάνονται ή πιστώνονται" -- text 17 x 100 = 1700. Reviewed. -/
theorem anchor_CYTax_sdcInterest : CYTax.sdcInterest = 1700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 20199), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(β)(iii): "(iii) άτομο του οποίου το συνολικό ετήσιο εισόδημα, περιλαμβανομένων και των τόκων, δεν υπερβαίνει το ποσό των δώδεκα χιλιάδων ευρώ (€12.000) ετησίως, έχει δικαίωμα επιστροφής της παρακρατηθείσας έκτακτης εισφοράς επί των τόκων πέραν του ποσού που αντιστοιχεί στο τρία επί τοις εκατόν (3%)" -- text 3 x 100 = 300. Reviewed. -/
theorem anchor_CYTax_sdcInterestLow : CYTax.sdcInterestLow = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 20199), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(β)(iii): "(iii) άτομο του οποίου το συνολικό ετήσιο εισόδημα, περιλαμβανομένων και των τόκων, δεν υπερβαίνει το ποσό των δώδεκα χιλιάδων ευρώ (€12.000) ετησίως, έχει δικαίωμα επιστροφής της παρακρατηθείσας έκτακτης εισφοράς επί των τόκων πέραν του ποσού που αντιστοιχεί στο τρία επί τοις εκατόν (3%)" -- text 12000 x 100 = 1200000. Reviewed. -/
theorem anchor_CYTax_sdcInterestLowLimit : CYTax.sdcInterestLowLimit = 1200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 26574), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(δ): "(δ) κάθε πρόσωπο που είναι κάτοικος στη Δημοκρατία το οποίο έχει εισόδημα από ενοίκια, σε ποσοστό τρία τοις εκατόν (3%) επί του ποσού των ακαθαρίστων ενοικίων μειωμένων κατά ποσοστό εικοσιπέντε τοις εκατόν (25%)" -- text 3 x 100 = 300. Reviewed. -/
theorem anchor_CYTax_sdcRent : CYTax.sdcRent = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_as_of_2025-11-07.txt (sha256 07c163dc93c09669, offset 26574), in force: SDC Law 117(I)/2002, CyLaw consolidation as of 7 Nov 2025 (an archived copy 20251107181827), the text in force in 2025 (before 245(I)/2025, in force 1.1.2026): art. 3(2)(δ), gross rent reduced by 25 % (base 75 %): "(δ) κάθε πρόσωπο που είναι κάτοικος στη Δημοκρατία το οποίο έχει εισόδημα από ενοίκια, σε ποσοστό τρία τοις εκατόν (3%) επί του ποσού των ακαθαρίστων ενοικίων μειωμένων κατά ποσοστό εικοσιπέντε τοις εκατόν (25%)". Reviewed. -/
theorem anchor_CYTax_sdcRentBase : CYTax.sdcRentBase = (100 - 25) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 40665), in force: GESY Law 89(I)/2001 art. 19, CyLaw consolidation fetched 19 Nov 2026; art. 19(1) last amended by 74(I)/2017 and 19(4) cap of 180 000 EUR in force throughout 2025 (the 2025 refund proviso of 19(4) does not touch the rates or the cap): art. 19(1)(α): "(α) Κάθε μισθωτός σε ποσοστό 2,65% επί των αποδοχών του" -- text 2.65 x 100 = 265. Reviewed. -/
theorem anchor_CYTax_gesyEmployee : CYTax.gesyEmployee = 265 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 40794), in force: GESY Law 89(I)/2001 art. 19, CyLaw consolidation fetched 19 Nov 2026; art. 19(1) last amended by 74(I)/2017 and 19(4) cap of 180 000 EUR in force throughout 2025 (the 2025 refund proviso of 19(4) does not touch the rates or the cap): art. 19(1)(γ): "(γ) κάθε αυτοτελώς εργαζόμενος σε ποσοστό 4,00% επί των αποδοχών του" -- text 4.00 x 100 = 400. Reviewed. -/
theorem anchor_CYTax_gesySelf : CYTax.gesySelf = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 40864), in force: GESY Law 89(I)/2001 art. 19, CyLaw consolidation fetched 19 Nov 2026; art. 19(1) last amended by 74(I)/2017 and 19(4) cap of 180 000 EUR in force throughout 2025 (the 2025 refund proviso of 19(4) does not touch the rates or the cap): art. 19(1)(δ): "(δ) κάθε συνταξιούχος σε ποσοστό 2,65% επί του ποσού της σύνταξής του" -- text 2.65 x 100 = 265. Reviewed. -/
theorem anchor_CYTax_gesyPension : CYTax.gesyPension = 265 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 41249), in force: GESY Law 89(I)/2001 art. 19, CyLaw consolidation fetched 19 Nov 2026; art. 19(1) last amended by 74(I)/2017 and 19(4) cap of 180 000 EUR in force throughout 2025 (the 2025 refund proviso of 19(4) does not touch the rates or the cap): art. 19(1)(ζ): "(ζ) κάθε εισοδηματίας σε ποσοστό 2,65% επί του εισοδήματός του" -- text 2.65 x 100 = 265. Reviewed. -/
theorem anchor_CYTax_gesyIncome : CYTax.gesyIncome = 265 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda0, offset 42097), in force: GESY Law 89(I)/2001 art. 19, CyLaw consolidation fetched 19 Nov 2026; art. 19(1) last amended by 74(I)/2017 and 19(4) cap of 180 000 EUR in force throughout 2025 (the 2025 refund proviso of 19(4) does not touch the rates or the cap): art. 19(4)(α): "(4)(α) Σε περίπτωση όπου το άθροισμα των αποδοχών, συντάξεων και εισοδημάτων του εισφορέα που αναφέρονται στις παραγράφους (α), (γ), (δ), (ε) και (ζ) του εδαφίου (1), είναι πέραν των εκατόν ογδόντα χιλιάδων ευρώ (€180.000), εισφορά καταβάλλεται μόνο επί του ποσού των εκατόν ογδόντα χιλιάδων ευρώ (€180.000)." -- text 180000 x 100 = 18000000. Reviewed. -/
theorem anchor_CYTax_gesyCap : CYTax.gesyCap = 18000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/govcy_si_rates_2024_20261212.txt (sha256 687824e81f6148e6, offset 656), in force: Social Insurance Services announcement of 27.11.2023 (gov.cy): rates applied from 1.1.2024 under SIL art. 5(1) proviso (actuarial study) until the 2029 step, i.e. in force throughout 2025; the SIL text itself prints 8,9 % (finding F1): "22,8% από το οποίο 8,8% καταβάλλεται από τον μισθωτό, 8,8% από τον εργοδότη και 5,2% από το Πάγιο Ταμείο της Δημοκρατίας." -- text 8.8 x 100 = 880. Reviewed. -/
theorem anchor_CYTax_siEmployeeRate : CYTax.siEmployeeRate = 880 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/govcy_si_rates_2024_20261212.txt (sha256 687824e81f6148e6, offset 806), in force: Social Insurance Services announcement of 27.11.2023 (gov.cy): rates applied from 1.1.2024 under SIL art. 5(1) proviso (actuarial study) until the 2029 step, i.e. in force throughout 2025; the SIL text itself prints 8,9 % (finding F1): "21,8% από το οποίο 16,6% καταβάλλεται από τον αυτοτελώς εργαζόμενο και 5,2% από το Πάγιο Ταμείο της Δημοκρατίας" -- text 16.6 x 100 = 1660. Reviewed. -/
theorem anchor_CYTax_siSelfRate : CYTax.siSelfRate = 1660 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sil_59_2010_cylaw_as_of_20250912.txt (sha256 f8a464bfd6a56021, offset 20085), in force: SIL 59(I)/2010 art. 5(1)(στ), CyLaw consolidation as of 12 Sep 2025 (an archived copy), in force from 1.1.2024 and throughout 2025 (rate printed by the statute; applied rate 8,8 % per the proviso): "(στ) 23,1%, από το οποίο 8,9% καταβάλλεται από τον μισθωτό, 8,9% από τον εργοδότη και 5,3% από το Πάγιο Ταμείο, από το έτος εισφορών που αρχίζει κατά ή μετά την 1η Ιανουαρίου 2024" -- text 8.9 x 100 = 890. Reviewed. -/
theorem anchor_CYTax_siEmployeeRateStatute : CYTax.siEmployeeRateStatute = 890 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sid_ceiling_2025_20261212.txt (sha256 ef442475ed8b4332, offset 2654), in force: Social Insurance Services notice of December 2024 (mlsi.gov.cy), SI (Contributions) Regulations reg. 8(1)-(2) and the art. 20 decree: monthly ceiling 5 551 EUR from 1.1.2025; the model takes 12 x the monthly ceiling as its annual ceiling (stated convention for evenly paid monthly earnings): "(β) Ανώτατο όριο για μηνιαίους εργοδοτούμενους: €5.551 από 1/1/2025". Reviewed. -/
theorem anchor_CYTax_siCeiling_2025 : CYTax.siCeiling = 12 * (5551 * 100) ∧ CYTax.siCeilingFor 2025 = 12 * (5551 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdc_117_2002_cylaw_20261119.txt (sha256 cb8b714fba7b1276, offset 10297), in force: SDC Law art. 3(1)(α) as replaced by 245(I)/2025, in force from 1.1.2026 (CyLaw consolidation fetched 19 Nov 2026), the 2026 rate the sunset finding compares: "(α) Κάθε άτομο που είναι κάτοικος στη Δημοκρατία, σε ποσοστό πέντε τοις εκατό (5%)" -- text 5 x 100 = 500. Reviewed. -/
theorem anchor_CYTax_sdcDividend2026 : CYTax.sdcDividend2026 = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι " -- text 19500 x 100 = 1950000. Reviewed. -/
theorem anchor_CYTax_cbCol1 : CYTax.cbCol1 = 1950000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι " -- text 39000 x 100 = 3900000. Reviewed. -/
theorem anchor_CYTax_cbCol2 : CYTax.cbCol2 = 3900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι " -- text 49000 x 100 = 4900000. Reviewed. -/
theorem anchor_CYTax_cbCol3 : CYTax.cbCol3 = 4900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 4221), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Α Επίδομα Τέκνου για οικογένειες με οικογενειακό εισόδημα έως €59.000 (1) (2) (3) (4) Ετήσιο Ετήσιο Ετήσιο Ετήσιο επίδομα για επίδομα για επίδομα για επίδομα για οικογένειες με οικογένειες με οικογένειες με οικογένειες με εισοδήματα εισοδήματα εισοδήματα εισοδήματα μέχρι €19.500 από από από Αριθμός τέκνων (ανά €19.500,01 €39.000,01 €49.000,01 στην οικογένεια εξαρτώμενο μέχρι €39.000 μέχρι " -- text 59000 x 100 = 5900000. Reviewed. -/
theorem anchor_CYTax_cbCol4 : CYTax.cbCol4 = 5900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 5559), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Β Επίδομα μονογονεϊκής οικογένειας Οικογενειακό εισόδημα Μηνιαίο επίδοµα για κάθε εξαρτώμενο τέκνο €0 - €39.000,00 € 212 €39.000,01 - €49.000,00" -- text 39000 x 100 = 3900000. Reviewed. -/
theorem anchor_CYTax_spLimitLow : CYTax.spLimitLow = 3900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2024_1_098.txt (sha256 a48b4e1fe0b40bb1, offset 5559), in force: Ν. 98(Ι)/2024 art. 4(α) and (δ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5006, 26.7.2024, cylaw arith copy), CBL Schedule Table A (para 4) and Table B (para 9), in force from 1.1.2024 (art. 5) and throughout 2025 (46(I)/2025 changes the para 2-4 limits, not these columns): "Πίνακας Β Επίδομα μονογονεϊκής οικογένειας Οικογενειακό εισόδημα Μηνιαίο επίδοµα για κάθε εξαρτώμενο τέκνο €0 - €39.000,00 € 212 €39.000,01 - €49.000,00" -- text 49000 x 100 = 4900000. Reviewed. -/
theorem anchor_CYTax_spLimitHigh : CYTax.spLimitHigh = 4900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gaz_2025_1_046.txt (sha256 51dffdfc13205168, offset 2034), in force: Ν. 46(Ι)/2025 art. 3(α)(ii) and (γ) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5034, 14.4.2025, cylaw arith copy), CBL Schedule para 2(γ)-(δ), in force from 1.1.2025 (art. 4); 49 000 / 59 000 EUR for one / two children are the Table A column limits of 98(I)/2024; no limit for 5+ children is the model sentinel 10^12 cents: "«(γ) Τις εξήντα τέσσερις χιλιάδες ευρώ (€64.000), όταν η οικογένεια έχει τρία (3) εξαρτώμενα τέκνα, (δ) Τις εξήντα εννέα χιλιάδες ευρώ (€69.000), όταν η οικογένεια έχει τέσσερα (4) εξαρτώμενα τέκνα: Νοείται ότι για οικογένειες με πέντε (5) ή περισσότερα εξαρτώμενα τέκνα δεν ισχύει οιοδήποτε ανώτατο εισοδηματικό όριο". Reviewed. -/
theorem anchor_CYTax_cbLimit_2025 : CYTax.cbLimit 1 = 49000 * 100 ∧ CYTax.cbLimit 2 = 59000 * 100 ∧ CYTax.cbLimit 3 = 64000 * 100 ∧ CYTax.cbLimit 4 = 69000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/2025_1_244.txt (sha256 db47f4833cbdecc4, offset 50676), in force: Ν. 244(Ι)/2025 art. 24(α) (Gazette Ε.Ε. Παρ. Ι(Ι) Αρ. 5070, 31.12.2025), ITL Second Schedule para 1(γ), in force from 1.1.2026 (art. 25): the 2026 scale of the timing findings: "«(γ) Από το φορολογικό έτος 2026 και μετέπειτα: Φορολογητέο Εισόδημα Φορολογικός Συντελεστής Για κάθε ευρώ μέχρι €22.000 0% Για κάθε ευρώ πάνω από €22.000 μέχρι €32.000 20% Για κάθε ευρώ πάνω από €32.000 μέχρι €42.000 25% Για κάθε ευρώ πάνω από €42.000 μέχρι €72.000 30% Για κάθε ευρώ πάνω από €72.000 35%»". Reviewed. -/
theorem anchor_CYTax_scale2026 : CYTax.scale2026 = TaxKernel.Schedule.ofList [(0, 0 * 100), (22000 * 100, 20 * 100), (32000 * 100, 25 * 100), (42000 * 100, 30 * 100), (72000 * 100, 35 * 100)] := by decide
