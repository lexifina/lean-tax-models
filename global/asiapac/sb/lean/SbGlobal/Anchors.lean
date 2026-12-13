import SbGlobal.Property
import SbGlobal.Social

/-!
# SbGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sb_stamp_duties_cap126_reprint20240205.pdf.txt (sha256 690eef29b19b604a, offset 21974), in force: Stamp Duties Act (Cap. 126), Schedule, revised reprint of 5 Feb 2024 (official reprint PDF saved in law/, text derived by pdftotext); no amendment for 2025-2026 found in law/: transfers 2 % to $25,000, 3 % to $50,000, 4 % above: "(i) where the consideration or amount exceeds $10,000 but does not exceed $25,000………………………………………… 2% (ii) where the consideration or amount exceed $25,000 but does not exceed $50,000………………………………………… 3% (iii) where the consideration or amount exceeds $50,000…….. 4%". Reviewed. -/
theorem anchor_SbGlobal_Property_sbTransferRateBp : SbGlobal.Property.sbTransferRateBp 10000 10000 = 0 ∧ SbGlobal.Property.sbTransferRateBp 10000 25000 = 2 * 100 ∧ SbGlobal.Property.sbTransferRateBp 10000 25001 = 3 * 100 ∧ SbGlobal.Property.sbTransferRateBp 10000 50000 = 3 * 100 ∧ SbGlobal.Property.sbTransferRateBp 10000 50001 = 4 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sb_stamp_duties_cap126_reprint20240205.pdf.txt (sha256 690eef29b19b604a, offset 18806), in force: Stamp Duties Act (Cap. 126), Schedule, revised reprint of 5 Feb 2024 (official reprint PDF saved in law/, text derived by pdftotext); no amendment for 2025-2026 found in law/: item 8 (1) lease rent 1.75 % / 2.25 % / 2.75 %: "(i) exceeds $200 but does not exceed $1,000………………. 1.75% (ii) exceeds $1,000 but does not exceed $10,000…………... 2.25% (iii) over $10,000………………………………………………… 2.75%". Reviewed. -/
theorem anchor_SbGlobal_Property_leaseRentRateBp : SbGlobal.Property.leaseRentRateBp 200 = 0 ∧ SbGlobal.Property.leaseRentRateBp 1000 = 175 ∧ SbGlobal.Property.leaseRentRateBp 1001 = 225 ∧ SbGlobal.Property.leaseRentRateBp 10000 = 225 ∧ SbGlobal.Property.leaseRentRateBp 10001 = 275 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sb_stamp_duties_cap126_reprint20240205.pdf.txt (sha256 690eef29b19b604a, offset 19215), in force: Stamp Duties Act (Cap. 126), Schedule, revised reprint of 5 Feb 2024 (official reprint PDF saved in law/, text derived by pdftotext); no amendment for 2025-2026 found in law/: item 8 (2) premium 2.25 % / 3.25 % / 4.25 %: "(i) exceeds $5,000 but does not exceed $20,000…………… 2.25% (ii) exceeds $20,000 but does not exceed $50,000………… 3.25% (iii) exceeds $50,000…………………………………………… 4.25%". Reviewed. -/
theorem anchor_SbGlobal_Property_leasePremiumRateBp : SbGlobal.Property.leasePremiumRateBp 5000 = 0 ∧ SbGlobal.Property.leasePremiumRateBp 20000 = 225 ∧ SbGlobal.Property.leasePremiumRateBp 20001 = 325 ∧ SbGlobal.Property.leasePremiumRateBp 50000 = 325 ∧ SbGlobal.Property.leasePremiumRateBp 50001 = 425 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sb_npf_cap109_schedule-2.md (sha256 91ac59a441146df6, offset 54), in force: Solomon Islands National Provident Fund Act (Cap. 109), Second Schedule, AG reprint as in force 5 Feb 2024 (endnotes to Act 17 of 2023), no later amendment found in the mirror: employer 12.5 cents per complete dollar (half cent rounded up) less 5 cents recoverable = net 7.5; s. 13(1)(a)(i) none if earned < $20.00. Tests: 1999 cents -> 0; 2000 cents = $20 -> 250-100 = 150; 199999 cents = $1999 -> 24987.5 up 24988 - 9995 = 14993; 1234567 cents = $12345 -> 154312.5 up 154313 - 61725 = 92588: "The monthly contribution by an employer under section 13(1) shall be twelve and one half cents in respect of each complete dollar in the amount of the wages of the employee for the preceding month, provided that for the total amount payable in respect of each employee for a month a half cent shall be rounded up to the next complete cent, and the amount which the employer may recover under section ". Reviewed. -/
theorem anchor_SbGlobal_Social_npfEmployerMonthCents_o4 : SbGlobal.Social.npfEmployerMonthCents 1999 = 0 ∧ SbGlobal.Social.npfEmployerMonthCents 2000 = 150 ∧ SbGlobal.Social.npfEmployerMonthCents 199999 = 14993 ∧ SbGlobal.Social.npfEmployerMonthCents 1234567 = 92588 := by decide
