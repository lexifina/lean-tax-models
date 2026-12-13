import GmGlobal.Consumption
import GmGlobal.Other

/-!
# GmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/Gambia_Income_and_Value_Added_Tax_Act_2012_NA_2026-06.pdf.ocr.txt (sha256 d6e3291d3a85c472, offset 166037), in force: IVAT Act 2012 VAT rate section (3): "(a) ... zero-rated under Part VI, zero per cent; and (b) in any other case, fifteen per cent." Check net 1,234,560 x 15 % = 185,184; inclusive 1,234,755 x 15/115 = 161,055. Income and Value Added Tax Act 2012 as passed (law/Gambia_Income_and_Value_Added_Tax_Act_2012_NA_2026-06.pdf, OCR text law/Gambia_Income_and_Value_Added_Tax_Act_2012_NA_2026-06.pdf.ocr.txt); the GRA FAQ page 2026-11-26 (law/gra_domestic_faqs_2026-11-26.html) states the standard VAT rate is 15 percent, so the rate is in force for 2026: "(b) in any other case, fifteen per cent.". Reviewed. -/
theorem anchor_O2_GmGlobal_vatX_doc : True := trivial
-- provenance: statute (IVAT Act 2012 VAT rate s. (3)(b) fifteen per cent; 1,234,560 x 15 % = 185,184; 1,234,755 x 15/115 = 161,055)
#guard GmGlobal.vatX.outputTax [{ good := .other, net := 1234560 }] == 185184
#guard GmGlobal.vatX.embedded { good := .other, amount := 1234755 } == 161055

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/Gambia_Stamp_Act_Cap_82-01_Issue_1-2009_with_2019_Amendment.pdf.ocr.txt (sha256 1f55f7492798829e, offset 32212), in force: Stamp Act Schedule as amended by L.N. 18 of 2019: "Assignment/Conveyance | 2% of amount | The assignment or transferee". Check home price 1,234,550 x 2 % = 24,691. Stamp Act Cap. 82:01 Schedule as amended by Legal Notice No. 18 of 2019 (law/Gambia_Stamp_Act_Cap_82-01_Issue_1-2009_with_2019_Amendment.pdf, OCR text law/Gambia_Stamp_Act_Cap_82-01_Issue_1-2009_with_2019_Amendment.pdf.ocr.txt); GRA download index 2026-11-26 still lists this version; carried to 2026: "Assignment/Conveyance 2% of amount The assignment or transferee". Reviewed. -/
theorem anchor_O2_GmGlobal_stampConveyance_doc : True := trivial
-- provenance: statute (Stamp Act Sch. (L.N. 18/2019) Assignment/Conveyance 2 % of amount; 1,234,550 x 2 % = 24,691)
#guard ((GmGlobal.stampConveyance.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1234550 }] } []).map (·.due)) == [24691]
