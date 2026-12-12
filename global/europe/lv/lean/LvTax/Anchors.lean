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
