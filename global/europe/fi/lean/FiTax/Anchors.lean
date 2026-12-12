import FiTax.Params

/-!
# FiTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 65775), in force: tuloverolaki 1535/1992, Finlex consolidated version up to 1141/2025 (in force 1.1.2026), 33 b § 1 mom as temporarily amended by 1086/2025 (8.12.2025-31.12.2027): 25/75 % up to the eight per cent (kahdeksan prosentin) return, 85/15 % above 150 000 euroa: "Muusta kuin julkisesti noteeratusta yhtiöstä saadusta osingosta 25 prosenttia on veronalaista pääomatuloa ja 75 prosenttia verovapaata tuloa siihen määrään saakka, joka vastaa varojen arvostamisesta verotuksessa annetussa laissa (1142/2005) tarkoitetulle osakkeen verovuoden matemaattiselle arvolle laskettua kahdeksan prosentin vuotuista tuottoa. Siltä osin kuin verovelvollisen saamien tällaisten o". Reviewed. -/
theorem anchor_FiTax_unlisted_33b1 : FiTax.unlistedReturnRate = 8 * 100 ∧ FiTax.unlistedCapitalPart = 25 * 100 ∧ FiTax.unlistedLimit = 150000 * 100 ∧ FiTax.unlistedCapitalPartAbove = 85 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 67511), in force: TVL 33 b § 2 mom, Finlex consolidated up to 1141/2025 (in force 1.1.2026): "Edellä 1 momentissa tarkoitetun vuotuisen tuoton ylittävältä osalta osingosta 75 prosenttia on ansiotuloa ja 25 prosenttia verovapaata tuloa.". Reviewed. -/
theorem anchor_FiTax_unlisted_33b2 : FiTax.unlistedEarnedPart = 75 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 212911), in force: TVL 95 § 1 kohta, Finlex consolidated up to 1141/2025 (in force 1.1.2026; 1 kohta unchanged): "95 § Tulonhankkimisvähennys Verovelvollinen saa vähentää palkkatulostaan: 1) tulonhankkimisvähennyksenä 750 euroa". Reviewed. -/
theorem anchor_FiTax_expenseDeduction : FiTax.expenseDeduction = 750 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 256303), in force: TVL 125 § 2 mom as amended by 1141/2025 (in force 1.1.2026): the rate stays 18 % (the 2026 maximum 3 430 € and phase-out differ from the 2025 model): "125 § Työtulovähennys Ansiotulosta valtiolle suoritettavasta tuloverosta vähennetään työtulovähennys. Siltä osin kuin vähennys ylittää ansiotulosta valtiolle suoritettavan tuloveron määrän, se tehdään kunnallisverosta, sairausvakuutuksen sairaanhoitomaksusta ja kirkollisverosta näiden verojen suhteessa. Vähennys lasketaan verovelvollisen veronalaisten palkkatulojen, muusta toiselle suoritetusta ty". Reviewed. -/
theorem anchor_FiTax_workCreditRate : FiTax.workCreditRate = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 259138), in force: TVL 125 § 3 mom, Finlex consolidated up to 1141/2025 (in force 2026): "Edellä 2 momentissa tarkoitettua vähennyksen enimmäismäärää korotetaan 1 200 eurolla, jos verovelvollinen on täyttänyt 65 vuotta ennen verovuoden alkua.". Reviewed. -/
theorem anchor_FiTax_workCreditAge65 : FiTax.workCreditAge65 = 1200 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 280168), in force: TVL 131 § 1 mom, Finlex consolidated up to 1141/2025 (in force 2026): "131 § Alijäämähyvityksen määrä Alijäämähyvitys on pääomatulon tuloveroprosentin mukainen osuus samana verovuonna syntyneestä 60 §:ssä tarkoitetusta pääomatulolajin alijäämästä, kuitenkin enintään 1 400 euroa.". Reviewed. -/
theorem anchor_FiTax_deficitMax : FiTax.deficitMax = 1400 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249075), in force: TVL 124 § 3 mom (pääomatulon tuloveroprosentti 30, the rate of the 131 § deficit credit), Finlex consolidated up to 1141/2025 (in force 2026): "Pääomatulosta suoritetaan tuloveroa 30 prosenttia ( pääomatulon tuloveroprosentti ).". Reviewed. -/
theorem anchor_FiTax_deficitRate : FiTax.deficitRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tvl_cons_fin20251141.txt (sha256 9ded1cb20bbe81e0, offset 249995), in force: TVL 124 § 4 mom as amended by 1141/2025 (in force 1.1.2026): rate 5,85 % unchanged (threshold 60 000 €; the 2025 model's 47 000 € is the 2025 threshold): "Luonnollisen henkilön on suoritettava eläketulon lisäveroa 5,85 prosenttia siltä osin kuin eläketulo vähennettynä eläketulovähennyksen määrällä ylittää 60 000 euroa.". Reviewed. -/
theorem anchor_FiTax_pensionSurtaxRate : FiTax.pensionSurtaxRate = 585 := by decide
