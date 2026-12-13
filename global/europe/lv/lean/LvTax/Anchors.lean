import LvTax.Params

/-!
# LvTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213057), in force: likums Par iedzīvotāju ienākuma nodokli 15. panta 2. daļa, likumi.lv redakcija 2026-07-01: 25,5 % up to the maximum contribution object, 33 % above: "2. Nodokļa likme, kas jāmaksā no gada apliekamā ienākuma, izņemot šā panta piektajā, sestajā, septītajā, 7. 1 , 7. 2 , astotajā, desmitajā, vienpadsmitajā, divpadsmitajā un 19. 2 daļā noteiktos ienākuma veidus, ir šāda: 1) 25,5 procenti — gada ienākuma daļai, kas nepārsniedz likumā "Par valsts sociālo apdrošināšanu" noteikto obligāto iemaksu objekta maksimālo apmēru; 2) 33 procenti — gada ienākuma". Reviewed. -/
theorem anchor_LvTax_iinSched : LvTax.iinSched = TaxKernel.Schedule.ofList [(0, 2550), (LvTax.maxObject, 33 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2026-07-01.txt (sha256 adf1bfdafbc1baf0, offset 37247), in force: likums Par valsts sociālo apdrošināšanu 14. panta 5. daļa, likumi.lv redakcija 2026-07-01: "Obligāto iemaksu un brīvprātīgo iemaksu objekta maksimālais apmērs gadā ir 105 300 euro". Reviewed. -/
theorem anchor_LvTax_maxObject : LvTax.maxObject = 105300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 213573), in force: IIN likums 15. panta 3. daļa, redakcija 2026-07-01: "3. Algas nodokļa likme, kas jāmaksā no mēneša apliekamā ienākuma (izņemot šā likuma 9. pantā minētos neapliekamos ienākumus), ja šā panta sešpadsmitajā daļā nav noteikts citādi, ir 25,5 procenti.". Reviewed. -/
theorem anchor_LvTax_wageRate : LvTax.wageRate = 2550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2026-07-01.txt (sha256 e4134e3dbb5ef8d0, offset 412259), in force: likums Par iedzīvotāju ienākuma nodokli, pārejas noteikumu 197. punkts 1) (04.12.2024 likuma redakcijā, in force 11.12.2024; the 2025 amount for the LvTax year 2025), redakcija 2026-07-01: "197. Piemērojot šā likuma 12. panta pirmo daļu, mēneša neapliekamais minimums: 1) 2025. gadā ir 510 euro mēnesī; 2) 2026. gadā ir 550 euro mēnesī.". Reviewed. -/
theorem anchor_LvTax_ntmMonth_2025 : LvTax.ntmMonth = 510 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 204451), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 13. panta 1.2 daļa: "Šā panta pirmās daļas 1. punktā minētais nodokļa atvieglojums par apgādībā esošu personu ir 250 euro mēnesī." -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_LvTax_depMonth : LvTax.depMonth = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 194670), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 12. panta 5. daļa: "neapliekamais minimums ir 12 000 euro gadā (šā likuma izpratnē — pensionāra neapliekamais minimums)" -- text 12000 x 100 = 1200000. Reviewed. -/
theorem anchor_LvTax_ntmPensioner : LvTax.ntmPensioner = 1200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 212486), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 15. panta 5. daļa: "5. Nodokļa likmi 25,5 procentu apmērā piemēro ienākumam no kapitāla, tai skaitā no kapitāla pieauguma." -- text 25.5 x 100 = 2550. Reviewed. -/
theorem anchor_LvTax_capitalRate : LvTax.capitalRate = 2550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 220968), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 15.1 panta 1. daļa ("trīs procenti" in words): "1. Nodokļa papildu likme, kas jāmaksā rezumējošā kārtībā no kopējā šā panta otrajā daļā noteiktā taksācijas gada ienākumu pārsnieguma virs 200 000 euro , ir trīs procenti.". Reviewed. -/
theorem anchor_LvTax_surtax_2025 : LvTax.surtaxRate = 3 * 100 ∧ LvTax.surtaxThreshold = 200000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 104420), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 10. panta 1.3 daļa: "minētie maksātāja attaisnotie izdevumi kopā nedrīkst pārsniegt 50 procentus no maksātāja taksācijas gada apliekamā ienākuma lieluma, bet ne vairāk kā 600 euro". Reviewed. -/
theorem anchor_LvTax_donation_2025 : LvTax.donationCap = 600 * 100 ∧ LvTax.donationPct = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 108387), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): 10. panta 1.9 daļa: "bet ne vairāk kā 4000 euro gadā." -- text 4000 x 100 = 400000. Reviewed. -/
theorem anchor_LvTax_pensionCap : LvTax.pensionCap = 400000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 395258), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): pārejas noteikumu 164. punkts: "ietur nodokli izmaksas vietā un iemaksā to vienotajā nodokļu kontā ne vēlāk kā ienākuma izmaksas mēnesim sekojošā mēneša 23. datumā, piemērojot maksātāja ieņēmumiem 25 procentu likmi." -- text 25 x 100 = 2500. Reviewed. -/
theorem anchor_LvTax_royaltyRate : LvTax.royaltyRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iin_2025-07-01.txt (sha256 690ebd7a904b8448, offset 399598), in force: likums "Par iedzīvotāju ienākuma nodokli", likumi.lv redaction as of 1.7.2025 (in force in 2025): pārejas noteikumu 171. punkts: "171. Vienotajā nodokļu kontā iemaksāto nodokli no šā likuma pārejas noteikumu 163. punktā minētā ienākuma attiecina un ieskaita šādā sadalījumā: 1) 80 procentus attiecina uz valsts sociālās apdrošināšanas obligātajām iemaksām" -- text 80 x 100 = 8000. Reviewed. -/
theorem anchor_LvTax_royaltySocialShare : LvTax.royaltySocialShare = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2025-07-01.txt (sha256 ba41235a8549cd99, offset 46560), in force: likums "Par valsts sociālo apdrošināšanu", likumi.lv redaction as of 1.7.2025 (in force in 2025): 18. panta 1. daļa: "(1) Obligāto iemaksu likme, ja darba ņēmējs tiek apdrošināts visiem sociālās apdrošināšanas veidiem, ir 34,09 procenti, no kuriem 23,59 procentus maksā darba devējs un 10,50 procentus — darba ņēmējs." -- text 10.50 x 100 = 1050. Reviewed. -/
theorem anchor_LvTax_eeRate : LvTax.eeRate = 1050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vsapl_2025-07-01.txt (sha256 ba41235a8549cd99, offset 43170), in force: likums "Par valsts sociālo apdrošināšanu", likumi.lv redaction as of 1.7.2025 (in force in 2025): 14.1 panta 1. daļa (in force from 1.1.2025): "(1) Pašnodarbinātie, kuru ienākumi mēnesī nesasniedz Ministru kabineta noteikto minimālo mēneša darba algu, reizi ceturksnī veic obligātās iemaksas pensiju apdrošināšanai 10 procentu apmērā no ienākuma." -- text 10 x 100 = 1000. Reviewed. -/
theorem anchor_LvTax_sePensionRate : LvTax.sePensionRate = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk786_2025-07-01.txt (sha256 7a9f143162ae39a1, offset 5128), in force: MK 17.12.2020. noteikumi Nr. 786, likumi.lv redaction in force from 1.1.2025: 9. punkts: "9. Obligāto iemaksu likme pašnodarbinātajam ir 31,07 % no obligāto iemaksu objekta." -- text 31.07 x 100 = 3107. Reviewed. -/
theorem anchor_LvTax_seFullRate : LvTax.seFullRate = 3107 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk786_2025-07-01.txt (sha256 7a9f143162ae39a1, offset 5509), in force: MK 17.12.2020. noteikumi Nr. 786, likumi.lv redaction in force from 1.1.2025: 10. punkts: "10. Obligāto iemaksu likme pašnodarbinātajam, kurš sasniedzis vecumu, kas dod tiesības saņemt valsts vecuma pensiju, vai kuram ir piešķirta valsts vecuma pensija (tai skaitā priekšlaicīgi), ir 29,36 % no obligāto iemaksu objekta." -- text 29.36 x 100 = 2936. Reviewed. -/
theorem anchor_LvTax_seFullRatePensionAge : LvTax.seFullRatePensionAge = 2936 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk786_2025-07-01.txt (sha256 7a9f143162ae39a1, offset 1848), in force: MK 17.12.2020. noteikumi Nr. 786, likumi.lv redaction in force from 1.1.2025: 3. punkts: "3. Obligāto iemaksu likme darba ņēmējam, kurš sasniedzis vecumu, kas dod tiesības saņemt valsts vecuma pensiju, vai kuram ir piešķirta valsts vecuma pensija (tai skaitā priekšlaicīgi), ir 30,02 % no obligāto iemaksu objekta. Obligāto iemaksu likmes sadalījums starp darba devēju un darba ņēmēju ir attiecīgi 20,77 % un 9,25 %." -- text 9.25 x 100 = 925. Reviewed. -/
theorem anchor_LvTax_eeRatePensioner : LvTax.eeRatePensioner = 925 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mk656_2025-07-01.txt (sha256 056aa2138e929994, offset 949), in force: MK 24.11.2015. noteikumi Nr. 656, 2. punkts in the redaction of MK noteikumi Nr. 680 (29.10.2024), likumi.lv redaction 1.1.2025-31.12.2025: "2. Minimālā mēneša darba alga normālā darba laika ietvaros ir 740 euro" -- text 740 x 100 = 74000. Reviewed. -/
theorem anchor_LvTax_minWage : LvTax.minWage = 74000 := by decide
