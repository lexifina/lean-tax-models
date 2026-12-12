import ZmGlobal.Y2026.Consumption
import ZmGlobal.Y2026.Pit

/-!
# ZmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 10376), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 17 (a), Charging Schedule para 5 (e), in operation 1 January 2026 (official Parliament PDF via an archived copy; amounts in words: no text_values): "(i) zero percent per annum on turnover that does not exceed thirty thousand Kwacha; (ii) four percent per annum on turnover between thirty thousand Kwacha and eight hundred thousand Kwacha; or (iii) sixteen percent per annum on turnover that exceeds eight hundred thousand Kwacha". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_Pit_rentalSched26 : ZmGlobal.Y2026.Pit.rentalSched26 = TaxKernel.Schedule.ofList [(0, 0), (30000, 400), (800000, 1600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 16690), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 s. 12, Appendix II (b), (d), in operation 1.1.2026: plastic carrier bags 30 -> 100 %, new headings 16 (arms) and 17 (cartridges) 30 %: "(b) in heading 12, in the Duty Rate Column opposite subheadings 3923.21.91 and 3923.29.91, by the deletion of the figure “30%” and the substitution therefor of the figure “100%”; (c) in heading 14— (i) by the deletion of subheadings 8703.40.90, 8703.50.90, 8703.60.90 and 8703.70.90; and (ii) by the insertion of the following new subheadings immediately after subheading 8703.33.90: Heading Descript". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_zmSubExcises26 : (ZmGlobal.Y2026.zmSubExcises26.map (·.adValoremBp)) = [100 * 100, 100 * 100, 30 * 100, 30 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 16529), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 Appendix II (a), from 1.1.2026: clear beer 2203.00.90 40 % (wine and spirits: separate anchor on Act No. 11 of 2025): "(a) in heading 4, in the Duty Rate Column opposite subheading 2203.00.90, by the deletion of the figure “50%” and the substitution therefor of the figure “40%”;". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_accises26 : ((ZmGlobal.Y2026.accises26.head?).map (·.advBp)) = some (40 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea11_2025.pdf.txt (sha256 249f40b61670e1af, offset 4991), in force: Customs and Excise (Amendment) Act No. 11 of 2025 Appendix (d), (e), from 19.8.2025, not amended by Act No. 18 of 2025: wine 22.04 and spirits Ex.22.08 80 %: "(d) heading 5, in the Duty Rate Column opposite headings 22.04 and 22.05, by the deletion of the figure “60%” and the substitution therefor of the figure “80%”; (e) heading 6, in the Duty Rate Column opposite subheadings 2207.10.00, 2207.20.10, 2207.20.90 and Ex.22.08, by the deletion of the figure “60%” and the substitution therefor of the figure “80%”". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_accises26_wine_spirits : (((ZmGlobal.Y2026.accises26.drop 1).take 2).map (·.advBp)) = [80 * 100, 80 * 100] := by decide
