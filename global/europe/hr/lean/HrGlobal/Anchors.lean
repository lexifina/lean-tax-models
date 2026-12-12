import HrGlobal.Consumption
import HrGlobal.Y2026.Pit.Params

/-!
# HrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 1864), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 4.: "Najviša mjesečna osnovica, prema članku 205. Zakona, umnožak je iznosa prosječne plaće i koeficijenta 6,00 te iznosi 11.958,00 eura". Reviewed. -/
theorem anchor_HrTax26_yp2026_maxMonthly : HrTax26.yp2026.maxMonthly = 1195800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 2489), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 6. red 1 (šifra 0101): 1.295,45 (joins the article reference in the number scanner; text_value is the coefficient 0,65 x 1.993,00): "djelatnost obrta – utvrđuje dohodak od samostalne djelatnosti 0,65 čl. 66. st. 1. t. 1. 1.295,45". Reviewed. -/
theorem anchor_HrTax26_yp2026_seBase : HrTax26.yp2026.seBase = 129545 ∧ 199300 * 65 / 100 = 129545 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2025_150_2237_naredba_doprinosi2026.txt (sha256 1ddcb5bb4f6f37e8, offset 5198), in force: Naredba o iznosima osnovica za obračun doprinosa za obvezna osiguranja za 2026. godinu (NN 150/2025, broj 2237), from 1.1.2026, članak 7. red 1 (šifra 0102): 0,4 x 1.993,00 = 797,20: "djelatnost obrta od koje se porez plaća prema paušalnom dohotku 0,4 čl. 70. 797,20". Reviewed. -/
theorem anchor_HrTax26_yp2026_pausalBase : HrTax26.yp2026.pausalBase = 79720 ∧ 199300 * 4 / 10 = 79720 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2505_zpd_20261211.txt (sha256 df5f33ad3e22bf5d, offset 1726), in force: Zakon o izmjenama i dopunama Zakona o porezu na dohodak, NN 152/2024-2505 (narodne-novine.nn.hr), in force 1.1.2025 and in 2026 (no later ZPD amendment is in law/; none checked beyond it); čl. 2 (ZPD čl. 14 st. 3 r.br. 2-10): "| 2. | Prvo uzdržavano dijete | 0,5 | 300,00 | 3. | Drugo uzdržavano dijete | 0,7 | 420,00 | 4. | Treće uzdržavano dijete | 1,0 | 600,00 | 5. | Četvrto uzdržavano dijete | 1,4 | 840,00 | 6. | Peto uzdržavano dijete | 1,9 | 1140,00 | 7. | Šesto uzdržavano dijete | 2,5 | 1500,00 | 8. | Sedmo uzdržavano dijete | 3,2 | 1920,00 | 9. | Osmo uzdržavano dijete | 4,0 | 2400,00 | 10. | Deveto uzdržavano dij". Reviewed. -/
theorem anchor_HrTax26_childCoefs : HrTax26.childCoefs = [5, 7, 10, 14, 19, 25, 32, 40, 49] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2505_zpd_20261211.txt (sha256 df5f33ad3e22bf5d, offset 3187), in force: Zakon o izmjenama i dopunama Zakona o porezu na dohodak, NN 152/2024-2505 (narodne-novine.nn.hr), in force 1.1.2025 and in 2026 (no later ZPD amendment is in law/; none checked beyond it); čl. 4 (ZPD čl. 19.a st. 2): "1. općina − nižu stopu u granicama od 15 % do 20 % te višu stopu u granicama od 25 % do 30 % 2. grad − nižu stopu u granicama od 15 % do 21 % te višu stopu u granicama od 25 % do 31 % 3. veliki grad i grad sjedište županije − nižu stopu u granicama od 15 % do 22 % te višu stopu u granicama od 25 % do 32 % 4. Grad Zagreb − nižu stopu u granicama od 15 % do 23 % te višu stopu u granicama od 25 % do ". Reviewed. -/
theorem anchor_HrTax26_rateRange : HrTax26.rateRange 1 = (1500, 2000, 2500, 3000) ∧ HrTax26.rateRange 2 = (1500, 2100, 2500, 3100) ∧ HrTax26.rateRange 3 = (1500, 2200, 2500, 3200) ∧ HrTax26.rateRange 4 = (1500, 2300, 2500, 3300) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nn2024_152_2508_pdv.txt (sha256 88ae98a1705467ca, offset 6937), in force: Zakon o izmjenama i dopunama Zakona o PDV-u, NN 152/2024 (čl. 90 as amended, in force 1.1.2025); no later amendment of čl. 90 known: "čiji godišnji promet u tuzemstvu nije bio veći od 60.000,00 eura oslobođen je plaćanja PDV-a na isporuke dobara i usluga obavljene u tuzemstvu". Reviewed. -/
theorem anchor_HrGlobal_Consumption_vat_threshold : HrGlobal.Consumption.vat.threshold = 60000 := by decide
