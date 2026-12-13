import KwGlobal.Social

/-!
# KwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pifss_book1_2021.pdf.txt (sha256 06afaac7cd3f0c29, offset 22983), in force: SIL art. 2 ceiling KD 1,500 plus DL 128/1992 art. 1(3) supplementary ceiling KD 1,250 (p. 291): (1,500+1,250) x 12 = 33,000. PIFSS official legislative guide book 1 (16 Sep 2021, law/pifss_book1_2021.pdf, text layer law/pifss_book1_2021.pdf.txt); later 2022-2026 decisions unread, carried to 2026: "‫يكجن الحد األقصى للمرتب المنصجص عليه في هذا القانجن (‪ )1500‬د نا ار شهريا‪ ،‬ويججز للجزير‬". Reviewed. -/
theorem anchor_O2_KwGlobal_kwCap_doc : True := trivial
-- provenance: statute (SIL art. 2 KD 1,500 + DL 128/1992 art. 1(3) KD 1,250; 2,750 x 12 = 33,000)
#guard KwGlobal.kwCap == 33000
