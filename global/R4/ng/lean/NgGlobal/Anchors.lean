import NgGlobal.Consumption
import NgGlobal.Corporate
import NgGlobal.CxeConcepts
import NgGlobal.HouseholdConcepts
import NgGlobal.Other
import NgGlobal.Y2026.Corporate
import NgGlobal.Y2026.Other
import NgGlobal.Y2026.Pit

/-!
# NgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 367118), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 58 and Fourth Schedule: first N800,000 at 0 %, next N2,200,000 at 15 %, next N9,000,000 at 18 %, next N13,000,000 at 21 %, next N25,000,000 at 23 %, above N50,000,000 at 25 %: "INDIVIDUALS' INCOME TAX RATES After the relief allowance and exemptions had been granted in accordance with sub- section of (1) of section 30 of this Act, the taxable income ascertained shall be taxed at the following rates – (a) First N800,000 at 0% ; (b) Next N2,200,000 at 15% ; (c) Next N9,000,000 at 18% ; (d) Next N13,000,000 at 21% ; (e) Next N25,000,000 at 23% ; and (f) Above N50,000,000 at ". Reviewed. -/
theorem anchor_NgGlobal_Y2026_Pit_sched26_a25 : NgGlobal.Y2026.Pit.sched26 = TaxKernel.Schedule.ofList [(0, 0), (800000, 15 * 100), (800000 + 2200000, 18 * 100), (800000 + 2200000 + 9000000, 21 * 100), (800000 + 2200000 + 9000000 + 13000000, 23 * 100), (800000 + 2200000 + 9000000 + 13000000 + 25000000, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 64222), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 30 (1) (vi): rent relief 20 % of annual rent, at most N500,000: "(vi) rent relief of 20% of annual rent paid, subject to a maximum of N500,000". Reviewed. -/
theorem anchor_NgGlobal_Y2026_Pit_rentReliefMax_a25 : NgGlobal.Y2026.Pit.rentReliefMax = 500000 ∧ NgGlobal.Y2026.Pit.rentReliefPct = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 305951), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 202: small company = gross turnover N100,000,000 or less and total fixed assets not exceeding N250,000,000: ""small company" a business that earns gross turnover of N100,000,000 or less per annum with total fixed assets not exceeding N250,000,000". Reviewed. -/
theorem anchor_NgGlobal_Y2026_Corporate_small26_a25 : NgGlobal.Y2026.Corporate.small26 { turnover := 100000000, assets := 250000000 } = true ∧ NgGlobal.Y2026.Corporate.small26 { turnover := 100000001, assets := 0 } = false ∧ NgGlobal.Y2026.Corporate.small26 { turnover := 0, assets := 250000001 } = false := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 95577), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 59 (1): development levy 4 % of assessable profits, small and non-resident companies excluded (profit 10 000 000 of a company with turnover 200 000 000 -> 400 000; a small company -> none): "59.—(1) Adevelopment levy of 4% is imposed on the assessable profits of all companies chargeable to tax under Chapters Two and Three of this Act, other than small companies and non-resident companies". Reviewed. -/
theorem anchor_NgGlobal_Y2026_Corporate_devLevy_a25 : ((NgGlobal.Y2026.Corporate.devLevy { turnover := 200000000, profit := 10000000 }).map (·.due)) = [10000000 * 4 / 100] ∧ ((NgGlobal.Y2026.Corporate.devLevy { turnover := 50000000, profit := 10000000 }).map (·.due)) = ([] : List Int) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 92982), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 56 (b): companies other than small companies 30 % (used for 2026 by Y2026.Corporate.citOther): "PART IX – RATES OF TAX 56. Tax shall be levied, for each year of assessment in respect of total profits of every company, in the case of — Motor vehicles Gifts Assets held in trust for charities Rates of tax for compa- nies Cap. T 14, LFN 2004 Nigeria Tax Act, 2025 A 428 2025 No. 7 (a) a small company, at 0% ; and (b) any other company, at the rate of 30% from the commencement of this Act". Reviewed. -/
theorem anchor_NgGlobal_citB2_a25 : NgGlobal.citB2.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 213994), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 147: VAT 7.5 % (reduced and zero rates not modelled): "VAT shall be charged on the value of all taxable supplies at the rate of 7.5%". Reviewed. -/
theorem anchor_NgGlobal_vatX_a25 : NgGlobal.vatX.standard = 75 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 397547), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Federal Republic of Nigeria Official Gazette No. 117 Vol. 112 of 26 June 2025, commencement [1st January, 2026] (NASS print, nass.gov.ng, fetched 28.11.2026; copied by A25 from exchange/law/NG, gunzipped to .pdf, text by pdftotext -raw, + ARCHIVE_INDEX), s. 130 and Ninth Schedule item 15: conveyance on sale 1.5 %, exempt where the property has a value of N10,000,000 or less: "• Where the property has a value of N10,000,000 or less • Where the transfer is between associated companies holding at least 90% shareholding in each other or through a third-party, provided it had been stamped upon initial purchase Conveyance or transfer on sale Relates to property less than N10,000,000". Reviewed. -/
theorem anchor_NgGlobal_Y2026_Other_exemptMax_a25 : NgGlobal.Y2026.Other.exemptMax = 10000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 233738), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 164 (2) R&D deduction cap. Conditions: R&D spend, turnover: input.: "equal to 5% of the turnover for that year". Reviewed. -/
-- provenance: statute (NTA 2025 s. 164 (2) '5% of the turnover' = 500 bp)
theorem anchor_NgGlobal_CxeConcepts_params26_rd_o6 : NgGlobal.CxeConcepts.params26.rd.map (·.capTurnoverBp) = some 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 232980), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 163 (5) donations cap. Conditions: listed recipient: not modelled (donation input taken as qualifying).: "equal to 10% of the profit before tax". Reviewed. -/
-- provenance: statute (NTA 2025 s. 163 (5) '10% of the profit before tax' = 1000 bp)
theorem anchor_NgGlobal_CxeConcepts_params26_don_o6 : NgGlobal.CxeConcepts.params26.don.map (·.capProfitBp) = some 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 225655), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 162 (1) (c) REIT exemption. Conditions: distributed share: input; 12-month distribution window: not modelled.: "where not less than 75% of the dividend". Reviewed. -/
-- provenance: statute (NTA 2025 s. 162 (1) (c) 'not less than 75%' = 7500 bp)
theorem anchor_NgGlobal_CxeConcepts_params26_reit_o6 : NgGlobal.CxeConcepts.params26.reit.map (·.minDistBp) = some 7500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 25623), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 14 (1) (a) motor-vehicle benefit. Conditions: acquisition cost: input; market-value fallback: not modelled.: "5% of the amount expended by the employer". Reviewed. -/
-- provenance: statute (NTA 2025 s. 14 (1) (a) '5% of the amount expended' = 500 bp)
theorem anchor_NgGlobal_HouseholdConcepts_carBikBp26_o6 : NgGlobal.HouseholdConcepts.carBikBp26 = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 27808), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 14 (6) accommodation benefit cap. Conditions: rental value, gross employment income: input.: "subject to a maximum of 20% of annual gross income". Reviewed. -/
-- provenance: statute (NTA 2025 s. 14 (6) 'maximum of 20% of annual gross income' = 2000 bp)
theorem anchor_NgGlobal_HouseholdConcepts_housingCapBp26_o6 : NgGlobal.HouseholdConcepts.housingCapBp26 = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ng_nta2025_act7_gazette117_nass_20261128_pdftotext.txt (sha256 df961200b5a6715d, offset 397255), in force: Nigeria Tax Act, 2025 (Act No. 7 of 2025), Official Gazette No. 117 Vol. 112, commencement 1 January 2026 (NASS print held in law/, A25 ARCHIVE_INDEX line). In force 2026. s. 130 and Ninth Schedule item 15 conveyance or transfer on sale, ad valorem 1.5 %, transferee (2026 family Y2026.Other.stampConveyance reuses this rate). Conditions: value > N10,000,000: modelled (Y2026.Other.exemptMax); associated-company exemption: not modelled.: "(see Conveyance or transfer on sale) Ad Valorem 1.5% Transferee". Reviewed. -/
-- provenance: statute (NTA 2025 Ninth Schedule item 15 'Ad Valorem 1.5%' = 150 bp)
theorem anchor_NgGlobal_stampConveyanceBp_o6 : NgGlobal.stampConveyanceBp = 150 := by decide
