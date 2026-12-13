import BzTax.Basic
import BzTax.Theorems

/-!
# BzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_2_schedule.md (sha256 60d8f99488c4fa8b, offset 1436), in force: Social Security (Contributions) Regulations Schedule Table 2 (S.I. 184 of 2020), "for the period January 6, 2020 until the declaration of the period of Table 3" (no declaration found in the mirror); in force 2026. Model keys rows by actual weekly earnings lower bound (70, 110, 140 ...) (employed person column): "$55.00 $4.02 $0.93 $4.95 7.31% $90.00 $6.58 $1.52 $8.10 7.31% $130.00 $9.51 $2.19 $11.70 7.31% $160.00 $10.86 $3.54 $14.40 6.79% $200.00 $12.66 $5.34 $18.00 6.33% $240.00 $14.46 $7.14 $21.60 6.02% $280.00 $16.26 $8.94 $25.20 5.81% $320.00 $18.06 $10.74 $28.80 5.64% $360.00 $19.81 $12.59 $32.40 5.50% $400.00 $21.46 $14.54 $36.00 5.37% $440.00 $23.00 $16.60 $39.60 5.23% $480.00 $24.42 $18.78". Reviewed.B. -/
theorem anchor_BzTax_ssTable2_o7b : BzTax.ssTable2.map (·.2) = [93, 152, 219, 354, 534, 714, 894, 1074, 1259, 1454, 1660, 1878] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_act40_2024_adj4.txt (sha256 8084e8ac9e566a93, offset 6416), in force: Income and Business Tax (Amendment) Act No. 40 of 2024 s. 4 (new Cap. 55 s. 16(1)-(2)); in force 2026: "(2) Any employed individual who is resident in Belize and whose total income in a basis year from all sources is less than twenty nine thousand dollars shall not be chargeable to tax in that year.". Reviewed.B. -/
theorem anchor_BzTax_chargeable_o7b : BzTax.chargeable 28999 = false ∧ BzTax.chargeable 29000 = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_act40_2024_adj4.txt (sha256 8084e8ac9e566a93, offset 5907), in force: Income and Business Tax (Amendment) Act No. 40 of 2024 s. 4 (new Cap. 55 s. 16(1)-(2)); in force 2026: "exceeds twenty-nine thousand dollars----------------------------------$20,000.00". Reviewed.B. -/
theorem anchor_BzTax_basicDeduction_o7b : BzTax.basicDeduction 29000 = 0 ∧ BzTax.basicDeduction 29001 = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_act40_2024_adj4.txt (sha256 8084e8ac9e566a93, offset 6134), in force: Income and Business Tax (Amendment) Act No. 40 of 2024 s. 4 (new Cap. 55 s. 16(1)-(2)); in force 2026; credit 2,250 - 75% x (TI - 29,000) in cents: TI 30,000 -> 225000 - 75000 = 150000: "does not exceed thirty two thousand dollars, a tax credit equivalent to the sum of two thousand two hundred fifty dollars ($2,250.00) less seventy five percent of the difference between total income and twenty-nine thousand dollars ($29,000.00).". Reviewed.B. -/
theorem anchor_BzTax_creditCents_o7b : BzTax.creditCents 30000 = 150000 ∧ BzTax.creditCents 29000 = 0 ∧ BzTax.creditCents 32001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_act40_2024_adj4.txt (sha256 8084e8ac9e566a93, offset 3284), in force: Act 40 of 2024 s. 3 (new Cap. 55 s. 6(3)) 25% and s. 4 (s.16); TI 40,000: 25% x 20,000 = $5,000 = 500000 cents; TI 30,000: 25% x 10,000 - 1,500 = $1,000 = 100000 cents; in force 2026: "shall be charged at the rate of twenty-five per centum of the chargeable income". Reviewed.B. -/
theorem anchor_BzTax_taxCents_o7b : BzTax.taxCents 40000 = 500000 ∧ BzTax.taxCents 30000 = 100000 ∧ BzTax.taxCents 28999 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_12_2.md (sha256 6dc0fa715ac7a074, offset 713), in force: Social Security Order for persons aged 65 and over, para 2(b)-(c) (Sub. Leg. Cap. 44, law mirror): 2.60/week payable by the employer only, so the employee contribution is 0 from 65; under 65, wages 52,000/52 = $1,000/week, top row of Table 3 (in force 4 Apr 2022, SSB 2019 Contribution Reform page): 52 x 23.40 = 1,216.80 = 121680 cents; in force 2026: "(c) the contribution shall be payable by the employer only". Reviewed.B. -/
theorem anchor_BzTax_person_o7b : (BzTax.person ({ age := 65, wages := 52000 } : TaxKernel.Adult) 0).ss = 0 ∧ (BzTax.person ({ age := 64, wages := 52000 } : TaxKernel.Adult) 0).ss = 121680 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_act40_2024_adj4.txt (sha256 8084e8ac9e566a93, offset 3284), in force: Act 40 of 2024 s. 3 (new Cap. 55 s. 6(3)), basis year 2020 onward; in force 2026: "shall be charged at the rate of twenty-five per centum of the chargeable income". Reviewed.B. -/
theorem anchor_BzTax_sched_o7b : BzTax.sched = TaxKernel.Schedule.ofList [(0, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_2_schedule.md (sha256 60d8f99488c4fa8b, offset 2128), in force: Social Security (Collection of Contributions) Regulations Schedule Table 3 "for the period declared by the Minister", in force from 4 Apr 2022 per the Social Security Board (law/ssb_2019_contribution_reform_2026-12-13.txt: "Apr. 4, 2022 – Onwards ... 10% ... $520/wk"); in force 2026. Model keys rows by actual weekly earnings lower bound (70, 110, 140 ... 500) (employed person column): "$55.00 $4.47 $1.03 $5.50 8.13% $90.00 $7.31 $1.69 $9.00 8.13% $130.00 $10.56 $2.44 $13.00 8.13% $160.00 $12.06 $3.94 $16.00 7.54% $200.00 $14.06 $5.94 $20.00 7.03% $240.00 $16.06 $7.94 $24.00 6.69% $280.00 $18.06 $9.94 $28.00 6.45% $320.00 $20.06 $11.94 $32.00 6.27% $360.00 $22.02 $13.98 $36.00 6.12% $400.00 $23.85 $16.15 $40.00 5.96% $440.00 $25.55 $18.45 $44.00 5.81% $480.00 $27.14 $20.86 $48.00". Reviewed.B. -/
theorem anchor_BzTax_ssTable3_o7b : BzTax.ssTable3.map (·.2) = [103, 169, 244, 394, 594, 794, 994, 1194, 1398, 1615, 1845, 2086, 2340] := by decide
