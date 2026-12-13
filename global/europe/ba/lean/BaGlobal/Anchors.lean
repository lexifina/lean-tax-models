import BaGlobal.Consumption
import BaGlobal.Corporate
import BaGlobal.F1Excise2
import BaGlobal.Y2026.Social

/-!
# BaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fbihvlada_zakon_doprinosi_sn33-25_20261211.txt (sha256 826a00f989ed369a, offset 2563), in force: Zakon o izmjenama i dopunama Zakona o doprinosima (SN FBiH 33/25, applied from 1.7.2025; fbihvlada.gov.ba text, fetched from the laptop) čl. 4: employer PIO 2,50 %, health 2,00 %; plus unemployment 0,50 % of čl. 10 t. 2 as in SN 14/08 (not amended, text not saved) = 5 %: "Član 4. U članu 10. u tački 2., riječi: " - 6,00% za penzijsko i invalidsko osiguranje, - 4,00% za osnovno zdravstveno osiguranje," zamjenjuju se riječima: " - 2,50% za penzijsko i invalidsko osiguranje, - 2,00% za osnovno zdravstveno osiguranje,".". Reviewed. -/
theorem anchor_BaGlobal_Y2026_Social_c26 : BaGlobal.Y2026.Social.c26.sched = TaxKernel.Schedule.flat (25 * 10 + 2 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uino_vat_law_09_05.txt (sha256 3d62c91392ac7989, offset 22167), in force: Zakon o porezu na dodanu vrijednost BiH (SG BiH 9/05, UINO PDF, text derived) čl. 23: standard rate 17 %; amendments 35/05, 100/08, 33/17, 46/23, 80/23, 20/25 leave čl. 23 unchanged (80/23 sets the čl. 57 (1) threshold at 100.000 KM, anchored separately): "Član 23. Standardna stopa Standardna stopa PDV-a na oporezivi promet dobara i usluga i uvoz dobara u Bosnu i Hercegovinu iznosi 17%.". Reviewed. -/
theorem anchor_BaGlobal_Consumption_vat : BaGlobal.Consumption.vat.standard = 17 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fmf_102394_zakon_o_porezu_na_dobit_fbih.txt (sha256 4185db669a50e894, offset 37572), in force: Zakon o porezu na dobit FBiH (SN FBiH 15/16 i 15/20, FMF consolidated text, listed in the FMF catalogue 26.11.2026) čl. 38 (7): withholding 10 %, dividends 5 %; points 1 000 000: "(7) Porez po odbitku plaća se po stopi 10%, a na dividende po stopi 5%.". Reviewed. -/
theorem anchor_BaGlobal_Corporate_wht : BaGlobal.Corporate.wht.amount { kind := .dividend, amount := 1000000 } = 5 * 1000000 / 100 ∧ BaGlobal.Corporate.wht.amount { kind := .interest, amount := 1000000 } = 10 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uio_odluka_sg79-25_cigarete_2026.md (sha256 ae0dbb4989d84f4a, offset 1797), in force: Odluka Upravnog odbora UIO o utvrđivanju specifične i minimalne akcize na cigarete i iznosa akcize na duhan za pušenje za 2026. godinu, Službeni glasnik BiH 79/25 (decided 29.12.2025), in force 1.1.2026 (čl. 1, 3(5)); mirror bosnia-and-herzegovina-law commit ecd61321, listed on uino.gov.ba propisi/porezi. čl. 2(1): 42 % + 82,50 KM per 1.000 komada; čl. 3(3): minimum 188,50 KM per 1.000 komada; čl. 3(6): minimum paid when higher. Conditions: cigarettes: modelled; pro rata for other pack sizes: modelled (per stick); smoking tobacco čl. 4: not modelled.: "utvrđuje se minimalna akciza u iznosu od 188,50 KM za 1.000 komada, odnosno 3,77 KM za pakovanje cigareta od 2". Reviewed.B. -/
-- provenance: statute (Odluka UIO SG BiH 79/25 čl. 2(1) « po stopi od 42% », « 82,50 KM za 1.000 komada »; čl. 3(3) « 188,50 KM za 1.000 komada »; per stick 82.5/1000 = 33/400, 188.5/1000 = 377/2000)
theorem anchor_BaGlobal_F1Excise2_rules26_o5b : BaGlobal.F1Excise2.rules26.map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp, r.minNum, r.minDen)) = [(33, 400, 4200, 377, 2000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uino_vat_law_amendment_80_23.txt (sha256 63e4973ae7ad3178, offset 2288), in force: Zakon o izmjeni Zakona o PDV (SG BiH 80/23, in force the eighth day after publication 24.11.2023) čl. 1: registration threshold of čl. 57 (1) 100.000 KM: "u članu 57. u stavu 1. riječi: "50.000 KM" zamjenjuju se riječima: "100.000 KM".". Reviewed. -/
theorem anchor_BaGlobal_Consumption_vat_threshold : BaGlobal.Consumption.vat.threshold = 100000 := by decide
