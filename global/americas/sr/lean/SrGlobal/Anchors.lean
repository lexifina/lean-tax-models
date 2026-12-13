import SrGlobal.Consumption
import SrGlobal.Corporate
import SrGlobal.Y2026.Model

/-!
# SrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/wet_btw_2022_sb121.txt (sha256 2fcd6d855c390aed, offset 5388), in force: Wet BTW 2022 (S.B. 2022 no. 121) art. 4 lid 1 « 10 (tien) procent » (1000 bp), art. 21 lid 1 « SRD 1.000.000,- (één miljoen Surinaamse dollar) of minder, is vrijgesteld »; S.B. 2022 no. 148 art. I C-D: art. 4 lid 3 « 5 (vijf) procent » (bijlage 4), lid 4 « 25 (vijfentwintig) procent » (bijlage 3); in force 2026 (Belastingdienst Suriname publishes these as the current BTW texts, Jan 2026). Conditions: classes by good: modelled (simplified mapping to bijlagen 1-4); 0 % bijlage 1 exports: not modelled in this record.: "Het tarief van de belasting bedraagt 10 (tien) procent.". Reviewed.b. -/
-- provenance: statute (Wet BTW 2022 art. 4 lid 1 10 %, lid 3 5 %, lid 4 25 % (S.B. 2022 no. 148), art. 21 SRD 1 000 000)
theorem anchor_SrGlobal_vat_o6b : SrGlobal.Consumption.vat.standard = 1000 ∧ SrGlobal.Consumption.vat.reduced = 500 ∧ SrGlobal.Consumption.vat.reduced2 = 2500 ∧ SrGlobal.Consumption.vat.threshold = 1000000 := ⟨rfl, rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/btw_sb2024_12_bijlage3.txt (sha256 4406dc30eb489b87, offset 3253), in force: Wet BTW 2022 bijlage 3 b as replaced by S.B. 2024 no. 12 (pp. 3-4): 8711.20.90 (>50-250 cm3), 8711.30.90 (>250-500), 8711.40.90 (>500-800), 8711.50.90 (>800) at 25 %; in force 2026. Conditions: CET code: input; the 125 cm3 floor of the heading: not modelled separately (band 50-250 carried as printed).: "Motorfietsen met een cilinderinhoud meer dan 125 cm³:". Reviewed.b. -/
theorem anchor_SrGlobal_motorcycleBand_o6b_doc : True := trivial
-- provenance: statute (bijlage 3 b, S.B. 2024 no. 12: bands 50-250, 250-500, 500-800, >800 cm3)
#guard SrGlobal.Consumption.motorcycleBand (Lean.Json.mkObj [("cetCode", Lean.Json.str "8711.20.90")]) == some (50, 250) && SrGlobal.Consumption.motorcycleBand (Lean.Json.mkObj [("cetCode", Lean.Json.str "8711.30.90")]) == some (250, 500)
#guard SrGlobal.Consumption.motorcycleBand (Lean.Json.mkObj [("cetCode", Lean.Json.str "8711.40.90")]) == some (500, 800) && SrGlobal.Consumption.motorcycleBand (Lean.Json.mkObj [("cetCode", Lean.Json.str "8711.50.90")]) == some (800, 0) && SrGlobal.Consumption.motorcycleBand (Lean.Json.mkObj [("cetCode", Lean.Json.str "8711.10.00")]) == none

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dividendbelasting_1973_dna.txt (sha256 8d6e0c74a206bb41, offset 3025), in force: Wet Dividendbelasting 1973 (G.B. 1973 no. 8, as amended to S.B. 1984 no. 109) art. 5 lid 1 « 25 percent van de opbrengst » (2500 bp), withheld by the company (art. 6); interest, royalties, services 0: no withholding provision for non-residents in IB 1922 (art. 27 lid 2 as replaced by S.B. 2024 no. 3); in force 2026 (no later amendment of art. 5 found in law/, exchange/law/SR or the law mirror). Conditions: Surinamese company paying dividend: modelled; gross-up when the company bears the tax (art. 5 lid 2, 100/75): not modelled.: "Artikel 5 1. De belasting bedraagt 25 percent van de opbrengst.". Reviewed.b. -/
-- provenance: statute (Wet Dividendbelasting 1973 art. 5 lid 1: 25 % = 2500 bp; other kinds 0)
theorem anchor_SrGlobal_wht_o6b : (SrGlobal.Corporate.wht.rules.map (·.rateBp)) = [0, 0, 0, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sr_ib1922_art36_gl_20261213.md (sha256 c733d70f6d1611a0, offset 78), in force: Inkomstenbelasting 1922 art. 36 lid 1 « naar een tarief van 36 percent » (3600 bp); lid 2 overbruggingsheffing lapsed 1.1.2004; held via Global law suriname-law (consolidation date of the mirror not stated); amendment check: S.B. 2024 no. 3 and S.B. 2025 no. 130 (held) do not amend art. 36; in force 2026. Conditions: lichamen, flat rate: modelled; sector regimes (mining agreements): not modelled.: "het belastbaar bedrag of het binnenlands belastbaar bedrag naar een tarief van 36 percent.". Reviewed.b. -/
-- provenance: statute (IB 1922 art. 36 lid 1: 36 % = 3600 bp)
theorem anchor_SrGlobal_regime_o6b : SrGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 3600 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sr_res_2026_5181_akb_gl_20261213.md (sha256 242f9a67f077b047, offset 2311), in force: Resolutie no. 5181/26 (2 July 2026) art. I: SRD 250 per child per month with effect from 1 March 2026 (held via Global law suriname-law besluiten/2026/041). Model 3000 = 250 x 12 applies the March figure to the whole of 2026; the January-February amount is not in a held text: FLAGGED for a person (whole-year application not settled). Conditions: max 4 children, age < 18: modelled; civil-servant and officials exclusions: not modelled.: "Met ingang van 1 maart 2026 de Algemene Kinderbijslaguitkering (akb-uitkering) te verhogen en vast te stellen op SRD 250,- (Tweehonderd vijftig Surinaamse Dollars).". Reviewed.b. -/
-- provenance: statute (Resolutie 5181/26 art. I: SRD 250 per month x 12 = 3000; whole-year application flagged)
theorem anchor_SrGlobal_akbAnnualPerChild26_o6b : SrGlobal.Y2026.akbAnnualPerChild26 = 250 * 12 := rfl
