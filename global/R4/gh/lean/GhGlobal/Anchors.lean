import GhGlobal.Capital
import GhGlobal.Corporate
import GhGlobal.Other
import GhGlobal.Y2026.Pit

/-!
# GhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_act1178_2026_notice.pdf.txt (sha256 fef4e442ba9a6fb2, offset 669), in force: GRA public notice "Amendments - Income Tax Act, 2026 (Act 1178)" (official GRA PDF), annual column, effective 1 September 2026; the Act text itself not available; columns join in the number scanner: no text_values: "First 7,056.00 - Next 80.00 5.00 Next 960.00 5.00 Next 100.00 10.00 Next 1,200.00 10.00 Next 2,900.00 17.50 Next 34,800.00 17.50 Next 16,000.00 25.00 Next 192,000.00 25.00 Next 30,332.00 30.00 Next 363,984.00 30.00 Exceeding 50,000.00 35.00 Exceeding 600,000.0". Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_sched26 : GhGlobal.Y2026.Pit.sched26 = TaxKernel.Schedule.ofList [(0, 0), (7056, 500), (7056 + 960, 1000), (7056 + 960 + 1200, 1750), (7056 + 960 + 1200 + 34800, 2500), (7056 + 960 + 1200 + 34800 + 192000, 3000), (600000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_ssnit_minmax_2026_notice.pdf.txt (sha256 f2dee005239ab599, offset 204), in force: SSNIT public notice of 13 January 2026 (official), under National Pensions Act 2008 (Act 766) s. 63 (3), from 1 January 2026: "has increased the maximum insurable earning for 2026 from GHS 61,000.00 to GHS 69,000.00" -- text 69000 x 1 = 69000. Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_mie26 : GhGlobal.Y2026.Pit.mie26 = 69000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_wht_page_2026-11-26.html (sha256 fdea7eb95b65291d, offset 108084), in force: GRA Withholding Tax page (fetched 26.11.2026), resident persons: dividends 8 % (final, Act 896 s. 115 as substituted by Act 1094); point 1 000 000 (the model's own test household): "Dividends</strong></p> </td> <td width="148"> <p style="text-align: left;"><strong>8</strong></p>". Reviewed. -/
theorem anchor_GhGlobal_divWht : ((GhGlobal.divWht.run [] GhGlobal.divWhtT []).map (·.due)) = [8 * 1000000 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_wht_page_2026-11-26.html (sha256 fdea7eb95b65291d, offset 108481), in force: GRA Withholding Tax page (fetched 26.11.2026), resident persons: rent on residential properties 8 %; point 1 000 000 (the model's own test household): "Rent on residential properties</strong></p> </td> <td width="148"> <p style="text-align: left;"><strong>8</strong></p>". Reviewed. -/
theorem anchor_GhGlobal_rentWht : ((GhGlobal.rentWht.run [] GhGlobal.rentWhtT []).map (·.due)) = [8 * 1000000 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_cit_page_2026-11-26.html (sha256 32c20b6132e38213, offset 119510), in force: GRA Corporate Income Tax page (gra.gov.gh, fetched 26.11.2026): general rate 25 % (Act 896 First Schedule para 3 (1)): "The general Corporate Income Tax rate is 25%.". Reviewed. -/
theorem anchor_GhGlobal_citR : GhGlobal.citR.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_cit_page_2026-11-26.html (sha256 32c20b6132e38213, offset 120839), in force: GRA Corporate Income Tax page (fetched 26.11.2026): company principally engaged in the hotel industry 22 % (Act 896 First Schedule para 3 (2)): "Company principally engaged in the hotel industry</p> </td> <td width="115"> <p>22</p>". Reviewed. -/
theorem anchor_GhGlobal_citS0 : GhGlobal.citS0.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_cit_page_2026-11-26.html (sha256 32c20b6132e38213, offset 121979), in force: GRA Corporate Income Tax page (fetched 26.11.2026): petroleum income tax 35 %: "Petroleum income tax</p> </td> <td width="115"> <p>35</p>". Reviewed. -/
theorem anchor_GhGlobal_citS1 : GhGlobal.citS1.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_cit_page_2026-11-26.html (sha256 32c20b6132e38213, offset 122074), in force: GRA Corporate Income Tax page (fetched 26.11.2026): mineral income tax 35 %: "Mineral income tax</p> </td> <td width="115"> <p>35</p>". Reviewed. -/
theorem anchor_GhGlobal_citS2 : GhGlobal.citS2.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_wht_page_2026-11-26.html (sha256 fdea7eb95b65291d, offset 111784), in force: GRA Withholding Tax page (fetched 26.11.2026), non-resident persons: management and technical service fees 20 %, royalties 15 % (dividends and interest anchored elsewhere / not printed for non-residents): "Management and technical service fees</strong></p> </td> <td width="148"> <p style="text-align: left;"><strong>20</strong></p> </td> </tr> <tr> <td width="422"> <p style="text-align: left;"><strong>Goods, works or any services</strong></p> </td> <td width="148"> <p style="text-align: left;"><strong>20</strong></p> </td> </tr> <tr> <td width="422"> <p style="text-align: left;"><strong>Royalties, na". Reviewed. -/
theorem anchor_GhGlobal_whtR : GhGlobal.whtR.amount { kind := .services, amount := 1000000 } = 20 * 1000000 / 100 ∧ GhGlobal.whtR.amount { kind := .royalty, amount := 1000000 } = 15 * 1000000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_gsl_page_2026-11-26.html (sha256 cc5d0661801e1c5e, offset 108148), in force: GRA Growth and Sustainability Levy page (fetched 26.11.2026; Act 1095 as extended): category C 2.5 % of profit before tax; point profit 10 000 000 (the model's own test company): "The Rate of Levy applicable is 5%, 1%, and 2.5% in respect of companies and institutions listed in the Category A, B and C of the Schedule to the Act". Reviewed. -/
theorem anchor_GhGlobal_gsl : ((GhGlobal.gsl.run [] GhGlobal.gslT0 []).map (·.due)) = [25 * 10000000 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_personal_tax_relief_page_2026-11-26.html (sha256 154667db875657f4, offset 108756), in force: Marriage/Responsibility relief, GRA official page https://gra.gov.gh/domestic-tax/personal-tax-relief/ fetched 2026-11-26 (Income Tax Act 2015, Act 896, Fifth Schedule); in force 2026: "The relief is GH¢1,200 per Year". Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_reliefFamily26_o7 : GhGlobal.Y2026.Pit.reliefFamily26 = 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_personal_tax_relief_page_2026-11-26.html (sha256 154667db875657f4, offset 108756), in force: Child education relief, GRA official page https://gra.gov.gh/domestic-tax/personal-tax-relief/ fetched 2026-11-26 (Income Tax Act 2015, Act 896, Fifth Schedule); in force 2026: "The relief is GH¢600 per Child per Year.". Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_reliefEducation26_o7 : GhGlobal.Y2026.Pit.reliefEducation26 = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_personal_tax_relief_page_2026-11-26.html (sha256 154667db875657f4, offset 108756), in force: Old age relief, GRA official page https://gra.gov.gh/domestic-tax/personal-tax-relief/ fetched 2026-11-26 (Income Tax Act 2015, Act 896, Fifth Schedule); in force 2026: "The relief is GH¢1,500 per Year.". Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_reliefAged26_o7 : GhGlobal.Y2026.Pit.reliefAged26 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_gra_paye_page_2026-11-26.html (sha256 856bdcdf4c73b019, offset 117675), in force: GRA PAYE page https://gra.gov.gh/domestic-tax/tax-types/paye/ fetched 2026-11-26 (Act 896 First Schedule, non-resident individual 25 %); in force 2026: "The chargeable income of non-resident individuals is generally taxed at a flat rate of 25%.". Reviewed. -/
theorem anchor_GhGlobal_Y2026_Pit_nrRate_o7 : GhGlobal.Y2026.Pit.nrRate = 2500 := by decide
