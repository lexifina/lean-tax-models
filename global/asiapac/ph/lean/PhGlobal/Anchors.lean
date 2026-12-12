import PhGlobal.Consumption

/-!
# PhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/train/p21.txt (sha256 e505837ecb52f439, offset 2831), in force: Republic Act No. 10963 (TRAIN, signed 19.12.2017), official copy (law/SOURCES.tsv: ra10963.pdf) with the OCR text by reviewer R3 in law/train, amending NIRC s. 109 (1) (BB): VAT-exempt below gross annual sales of P3,000,000 (the 12 % rate of s. 106 is not anchored here): "“(BB) Sale or lease of goods or properties or the performance of services other than the transactions mentioned in the preceding paragraphs, the gross annual sales and/or receipts do not exceed the amount of Three million pesos (P3,000,000).". Reviewed. -/
theorem anchor_PhGlobal_Consumption_vat : PhGlobal.Consumption.vat.threshold = 3000000 := by decide
