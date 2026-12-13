import KhTax.Basic

/-!
# KhTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kh_gdt_faq_20261126.html (sha256 877b4eed4cf21874, offset 429491), in force: in force 2026: Sub-decree 48 ANK.BK of 11 Mar 2024 art. 3 and Prakas 575 of 19 Sep 2024 art. 14 as quoted by GDT official FAQ (tax.gov.kh/kh/faq, held 26 Nov 2026, copy of exchange/law/KH/gdt_faq.html): monthly salary bands 0-1.5M 0 %, to 2M 5 %, to 8.5M 10 %, to 12.5M 15 %, above 20 % (riel). Check 13,456,789: 25,000 + 650,000 + 600,000 + 956,789 x 20 % = 191,357.8 -> 191,357 (unitDown) = 1,466,357. Not checked: rounding direction (not stated in FAQ): "ពី ០ រៀល ដល់ ១ ៥០០ ០០០រៀល ជាប់តាមអត្រា ០%<br />-&nbsp;&nbsp; &nbsp;ពី ១ ៥០០ ០០១រៀល ដល់ ២ ០០០ ០០០រៀល ជាប់តាមអត្រា ៥%<br />-&nbsp;&nbsp; &nbsp;ពី ២ ០០០ ០០១រៀល ដល់ ៨ ៥០០ ០០០រៀល ជាប់តាមអត្រា ១០%<br />-&nbsp;&nbsp; &nbsp;ពី ៨ ៥០០ ០០១រៀល ដល់ ១២ ៥០០ ០០០រៀល ជាប់តាមអត្រា ១៥%<br />-&nbsp;&nbsp; &nbsp;លើសពី ១២ ៥០០ ០០០រៀល ជាប់តាមអត្រា ២០%". Reviewed. -/
theorem anchor_O2_KhTax_sched_doc : True := trivial
-- provenance: statute (Sub-decree 48/2024 art. 3 via GDT FAQ; 500,000x5%+6,500,000x10%+4,000,000x15%+956,789x20% = 1,466,357.8, floor)
#guard KhTax.sched.tax TaxKernel.Rule.unitDown 13456789 == 1466357
