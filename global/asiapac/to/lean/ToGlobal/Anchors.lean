import ToGlobal.Consumption
import ToGlobal.FinalWages
import ToGlobal.RetirementAge
import ToGlobal.Social
import ToGlobal.TariffItems

/-!
# ToGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_cta_sec5.md (sha256 0e101e2ec5fb014d, offset 364), in force: Consumption Tax Act 2003 s. 5(3)(a) 15 %, s. 6(1) registration at $100,000 or more (model threshold 99,999 = last turnover not registered; mirror_cta_sec6.md); consolidated text in the law mirror, in force 2026: "(3) (a) The rate of Consumption Tax shall be 15 per cent". Reviewed.B. -/
theorem anchor_ToGlobal_Consumption_vat_o7b : ToGlobal.Consumption.vat.standard = 1500 ∧ ToGlobal.Consumption.vat.threshold = 99999 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_excise_no3_2021_cl2.md (sha256 7a5a75f8aa1957b5, offset 238), in force: Excise Tax (Amendment) (No.3) Order 2021 cl. 2 (fuel 65 seniti per litre, made 23 July 2021); Excise Tax (Amendment) (No.2) Order 2020 (mirror_excise_no2_2020.md: "2402.10.10 --- Manufactured in Tonga $580 per kg", "2401.10.90 ---Other $750 per kg"); no later amendment of these lines found in the mirror; in force 2026: "2710.12.11 ---- Aviation Spirit 65 seniti per lt". Reviewed.B. -/
theorem anchor_ToGlobal_Consumption_exciseRules_o7b : ToGlobal.Consumption.exciseRules.map (fun r => (r.perKgNum, r.perUnitNum, r.perUnitDen)) = [(750, 0, 1), (750, 0, 1), (580, 0, 1), (580, 0, 1), (0, 65, 100), (0, 65, 100), (0, 65, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_ita_sec2.md (sha256 6b52d89bb048bd78, offset 3441), in force: Income Tax Act (Cap. 11.05) s. 2 definition of income year; model year key Y = 1 July Y to 30 June Y+1; in force 2026: "(b) in any other case, the period of 12 months ending on 30 June;". Reviewed.B. -/
def anchor_ToGlobal_FinalWages_receiptInYear_o7b : Bool := (ToGlobal.FinalWages.receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Lean.Json.mkObj [("date", Lean.Json.str "2026-07-01")]) == some true) && (ToGlobal.FinalWages.receiptInYear? { id := "y", year := 2026, household := { id := "y" } } (Lean.Json.mkObj [("date", Lean.Json.str "2026-06-30")]) == some false)
-- provenance: statute (boundary cases from the quoted text; checked by #guard)
#guard anchor_ToGlobal_FinalWages_receiptInYear_o7b

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_nrbf_sec2.md (sha256 f4014ea310486267, offset 3446), in force: National Retirement Benefits Fund Act (Cap. 8.08) s. 2 definitions of "employee" (aged 15 or more and under the retirement age) and "retirement age" (60, or up to 70 as notified by the employer); in force 2026: ""employee" means any person aged 15 years or more and under the retirement age". Reviewed.B. -/
def anchor_ToGlobal_RetirementAge_eligible_o7b : Bool := ((ToGlobal.RetirementAge.eligible { age := 14, wages := 30000 } Lean.Json.null 1).1 == 0) && ((ToGlobal.RetirementAge.eligible { age := 40, wages := 30000 } Lean.Json.null 1).1 == 30000) && ((ToGlobal.RetirementAge.eligible { age := 61, wages := 30000 } Lean.Json.null 1).1 == 0)
-- provenance: statute (boundary cases from the quoted text; checked by #guard)
#guard anchor_ToGlobal_RetirementAge_eligible_o7b

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_nrbf_sch2.md (sha256 09a741f17fefcec4, offset 301), in force: National Retirement Benefits Fund Act (Cap. 8.08) Second Schedule (s. 20), after the first five years: employers 7.5 per cent, employees 5 per cent; in force 2026: "After the first five years of this 7.5 per cent 5 per cent Act". Reviewed.B. -/
theorem anchor_ToGlobal_Social_nrbfEmployerRate_o7b : ToGlobal.Social.nrbfEmployerRate = 750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_nrbf_sec2.md (sha256 f4014ea310486267, offset 3446), in force: National Retirement Benefits Fund Act (Cap. 8.08) s. 2 definitions of "employee" (aged 15 or more and under the retirement age) and "retirement age" (60, or up to 70 as notified by the employer); in force 2026: ""employee" means any person aged 15 years or more and under the retirement age". Reviewed.B. -/
def anchor_ToGlobal_Social_nrbfEligibleWages_o7b : Bool := (ToGlobal.Social.nrbfEligibleWages { age := 14, wages := 30000 } Lean.Json.null == 0) && (ToGlobal.Social.nrbfEligibleWages { age := 40, wages := 30000 } Lean.Json.null == 30000) && (ToGlobal.Social.nrbfEligibleWages { age := 61, wages := 30000 } Lean.Json.null == 0)
-- provenance: statute (boundary cases from the quoted text; checked by #guard)
#guard anchor_ToGlobal_Social_nrbfEligibleWages_o7b

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_excise_2022_cl2.md (sha256 d42f8f72a127ae98, offset 241), in force: Excise Tax (Amendment) Order 2022 cl. 2 (2402.20.11 TOP 300/kg, made 2 Nov 2022); No.3 Order 2021 cl. 2 fuel 65 seniti/l; No.2 Order 2020 580/750 per kg; in force 2026: "2402.20.11 ----Cigarettes manufactured in Tonga $300 per kg". Reviewed.B. -/
theorem anchor_ToGlobal_TariffItems_itemRule_o7b : (ToGlobal.TariffItems.itemRule .petrol "" none).map (·.perUnitNum) = some 65 ∧ (ToGlobal.TariffItems.itemRule .cigarettes "2402.20.11" none).map (·.perKgNum) = some 300 ∧ (ToGlobal.TariffItems.itemRule .cigarettes "2402.20.19" none).map (·.perKgNum) = some 580 ∧ (ToGlobal.TariffItems.itemRule .cigarettes "2402.20.90" (some true)).map (·.perKgNum) = some 750 := by decide
