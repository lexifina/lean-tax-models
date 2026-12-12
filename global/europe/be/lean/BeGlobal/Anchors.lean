import BeGlobal.Y2026.Pit.Years

/-!
# BeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/famiris_montants_20261211.txt (sha256 3d59ef28374f0aa7, offset 6782), in force: Famiris (Brussels family allowance administration), "Montants des allocations familiales bruxelloises", montants indexés selon l'indice en vigueur depuis le 01/09/2026, page fetched 2026-12-11 (ordonnance du 25 avril 2019, amounts at the index): "Né avant le 01/12/2019 Né à partir du 01/12/2019 0 – 11 ans 181,10 € 194,04 € 12 – 17 ans 194,04 € 206,98 € 18 – 24 ans (pas d'études supérieures) 194,04 € 206,98 € 18 – 24 ans (études supérieures) 206,97 € 219,91 € Exception : pour tout enfant ne bénéficiant pas d’un supplément social, d’un supplément d’orphelin ou d’un supplément pour enfant handicapé, le montant de base n’augmente pas avec l’âg". Reviewed. -/
theorem anchor_BETax26_famSep26 : BETax26.famSep26.base011 = 19404 ∧ BETax26.famSep26.base1217 = 20698 ∧ BETax26.famSep26.base011 - BETax26.famSep26.deduct = 18110 ∧ BETax26.famSep26.plafond1 = 4139940 ∧ BETax26.famSep26.plafond2 = 6009591 ∧ BETax26.famSep26.soc1 = (5174, 6468) ∧ BETax26.famSep26.soc2mono = (10349, 11642) ∧ BETax26.famSep26.soc3mono = (16817, 18110) ∧ BETax26.famSep26.soc2 = (9055, 10349) ∧ BETax26.famSep26.soc3 = (14230, 15523) ∧ BETax26.famSep26.mid2 = 3234 ∧ BETax26.famSep26.mid3 = 9314 := by decide
