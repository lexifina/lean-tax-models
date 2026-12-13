import KeGlobal.Capital
import KeGlobal.Consumption
import KeGlobal.Corporate
import KeGlobal.Customs
import KeGlobal.CxeConcepts
import KeGlobal.HouseholdConcepts
import KeGlobal.MF
import KeGlobal.Property
import KeGlobal.Social
import KeGlobal.Y2026.Consumption
import KeGlobal.Y2026.Pit
import KeGlobal.Y2026.Social

/-!
# KeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_value_added_tax_act_2026_kra_official.pdf.txt (sha256 742f93e5915805e8, offset 31232), in force: 2026: "the rate of tax for the following items shall be eight percent of the taxable value". Reviewed.B. -/
-- provenance: statute (VAT Act 2013 s. 5 (2A), KRA consolidation 2026: petroleum products taxed at "eight percent of the taxable value"; 8 % = 800 bp)
theorem anchor_KeGlobal_Y2026_vatFuel26_o5b : KeGlobal.Y2026.vatFuel26.reduced = 8 * 100 ∧ KeGlobal.Y2026.vatFuel26.rateOf .petrol = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 345138), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 2 (a) (ix): 6.00 shillings in each twenty shillings (30 %) for the year of income 2021 and each subsequent year: "2. The corporate rate of tax shall be– (a) in the case of a resident company– Rate in each twenty shillings (i) deleted by Act No. 19 of 2026, s. 21(a) (ii) for the year of income 1990 8.50 (iii) for the year of income 1991 8.00 (iv) for the year of income 1992 7.50 (v) for the year of income 1993 upto and including 7.00 the year of income 1997 (vi) for the year of income 1998 up to and including ". Reviewed. -/
theorem anchor_KeGlobal_ct : KeGlobal.ct.sched = TaxKernel.Schedule.flat (6 * 10000 / 20) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_value_added_tax_act_2026_kra_official.pdf.txt (sha256 742f93e5915805e8, offset 30802), in force: Value Added Tax Act (Cap. 476), KRA official consolidation 2026, s. 5 (2) (b): sixteen per cent: "(2) The rate of tax shall be— (a) in the case of a zero-rated supply, zero per cent; or (aa) deleted by Act No. 4 of 2023, s. 30(a); (ab) deleted by Act No. 4 of 2023, s. 30(b); (b) in any other case, sixteen per cent". Reviewed. -/
theorem anchor_KeGlobal_vatK : KeGlobal.vatK.standard = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_excise_sch1_mirror_20261213.md (sha256 a1a2fa2dc0ee0db5, offset 2398), in force: 2026: "22.50 per centilitre of pure alcohol". Reviewed.B. -/
-- provenance: statute (Excise Duty Act 2015 First Schedule Part I (Kenya Law version 2025-07-01; Finance Act 2026 s. 36 leaves these lines unchanged): beer/wine "KSh. 22.50 per centilitre of pure alcohol", spirits "KSh. 10 per centilitre of pure alcohol", waters "Shs. 6.41 per litre", cigarettes "KSh. 4,100 per mille", motor spirit "21,953.02" and gas oil "11,370.99" per 1,000 litres)
theorem anchor_KeGlobal_excises_o5b : KeGlobal.excises.map (·.perUnitNum) = [2250, 2250, 1000, 641, 4100, 2195302, 1137099] ∧ KeGlobal.excises.map (·.perUnitDen) = [1, 1, 1, 100, 1000, 100000, 100000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_eac_cet2022_upd_jun2025.pdf.txt (sha256 b7752d0cb80c17e1, offset 1482), in force: 2026: "maximum rate of 35 per centum". Reviewed.B. -/
-- provenance: statute (EAC Common External Tariff 2022 version updated June 2025, L.N. EAC/117/2022 para 1 (bands 0, 10, 25 and "a maximum rate of 35 per centum"); lines 2202.10.00, 2203.00.90, 2204.10.00, 2204.21.00, 2208.30.00, 2402.20.10: 35%; 2710.12.20, 2710.19.22, 2710.19.31, 2710.19.32, 2710.19.39, 3004.90.00: 0%; 6109.10.00: 25%; 8517.13.00: 0%; 8703.23.90: 25%)
theorem anchor_KeGlobal_tariff_o5b : KeGlobal.tariff.lines.map (·.adValoremBp) = [3500, 3500, 3500, 3500, 3500, 3500, 0, 0, 0, 0, 0, 0, 2500, 0, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 455972), in force: 2026: "The rate of turnover tax shall be one point ﬁve percent of the gross receipts". Reviewed.B. -/
-- provenance: statute (ITA Cap. 470 s. 12C (1) "more than one million shillings but does not exceed ... twenty-five million shillings" (min 1,000,001, max 25,000,000); Third Schedule Head B para 9 "one point five percent of the gross receipts" (150 bp); para 2 (f) EPZ enterprise "exempted from paying any corporation tax for a period of ten years" (years 1-10 at 100 %))
theorem anchor_KeGlobal_CxeConcepts_params26_o5b : KeGlobal.CxeConcepts.params26.year = 2026 ∧ KeGlobal.CxeConcepts.params26.turn.map (·.minTurnover) = some (1000000 + 1) ∧ KeGlobal.CxeConcepts.params26.turn.map (·.maxTurnover) = some 25000000 ∧ KeGlobal.CxeConcepts.params26.turn.map (·.bands) = some [(-1, 3 * 100 / 2)] ∧ KeGlobal.CxeConcepts.params26.hol.map (·.sched) = some [(1, 10, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 135972), in force: 2026: "whose turnover from business is more than one million shillings but does not exceed or is not expected to exceed twenty-". Reviewed.B. -/
-- provenance: statute (ITA Cap. 470 s. 12C (1): turnover tax for a person "whose turnover from business is more than one million shillings but does not exceed or is not expected to exceed twenty-five million shillings"; keTot uses keTotLower with > and keTotUpper with <=)
theorem anchor_KeGlobal_HouseholdConcepts_keTot_o5b : KeGlobal.HouseholdConcepts.keTotLower = 1000000 ∧ KeGlobal.HouseholdConcepts.keTotUpper = 25000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 145610), in force: 2026: "less than twelve and one-half per cent of". Reviewed.B. -/
-- provenance: statute (ITA Cap. 470 s. 7 (2): dividend not chargeable unless received by a company which "controls directly or indirectly less than twelve and one-half per cent of the voting power"; 12.5 % = 1,250 bp, used by exemptDivs via divParticipationMinBp)
theorem anchor_KeGlobal_MF_exemptDivs_o5b : KeGlobal.MF.divParticipationMinBp = 25 * 100 / 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_stamp_duty_schedule_mirror_20261213.md (sha256 8503a8f1b55e79f7, offset 10211), in force: 2026: "in excess of Sh. 2.000 ......... | Sh. 40". Reviewed.B. -/
-- provenance: statute (Stamp Duty Act Cap. 480 Schedule item 12A, conveyance within a municipality: "for every Sh. 1,000 ... in excess of Sh. 2.000 ... Sh. 40" (4 %); KES 1,000,000 home -> 1,000,000 * 40 / 1,000 = 40,000)
theorem anchor_KeGlobal_stamp_o5b : (KeGlobal.stamp.run [] KeGlobal.stampT []).map (·.due) = [1000000 * 40 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_nita_order_ln113_2007.txt (sha256 c6c42a62dd2bd5b7, offset 3706), in force: 2026: "a levy of six hundred shillings per employee per year". Reviewed.B. -/
-- provenance: statute (Industrial Training (Training Levy) Order, L.N. 113 of 2007 para 4 (1), version 2022-12-31: "a levy of six hundred shillings per employee per year"; 12 employees -> 12 * 600 = 7,200)
theorem anchor_KeGlobal_nita_o5b : (KeGlobal.nita.run [] KeGlobal.nitaT []).map (·.due) = [12 * 600] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_nssf_year4_notice_gaa_20261211.txt (sha256 7d9356ca7e881416, offset 878), in force: NSSF Notice to Employers, Year 4 (2026) contribution rates (Government Advertising Agency, gaa.go.ke): from February 2026 LEL 9,000, UEL 108,000, 6 % each side (maximum 540 + 5,940); NSSF Act Cap. 258 Third Schedule (law/ke_nssf_act_2013_nssf_official.pdf): Year 3 UEL = 2 x NAE and Year 4 = 3 x NAE, so January 2026 (Year 3, ended 31.1.2026 per the notice) is capped at 2 x 108,000 / 3 = 72,000; points 50,000 and 200,000 a month: "Year 4 Contribution Rates 2026 In Accordance of the Third Schedule of the NSSF Act (Cap 258) Category Amount in Kshs. Lower Earning Limit (Tier 1) 9,000.00 Contribution on Lower Limit (6% of lower limit) Maximum Contribution by Employee 540.00 Maximum Contribution by Employer 540.00 Maximum Tier 1 (per employee) NSSF Contributions from February, 2026 1,080.00 Upper Earning Limit (Tier 2) 108,000.0". Reviewed. -/
theorem anchor_KeGlobal_Y2026_nssfAmount26 : KeGlobal.Y2026.nssfAmount26 (12 * 50000) = 12 * (6 * 50000 / 100) ∧ KeGlobal.Y2026.nssfAmount26 (12 * 200000) = 6 * (2 * (108000 / 3)) / 100 + 11 * (540 + 5940) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 358042), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 5 (e): qualifying dividend 5 %, final; point 1 000 000: "(e) in respect of a qualifying dividend, ﬁve per cent of the amount payable which is a ﬁnal tax;". Reviewed. -/
theorem anchor_KeGlobal_divWht : (KeGlobal.divWht.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due) = [5 * 1000000 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 361539), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 10: residential rental income 7.5 % of gross receipts; point 1 000 000: "10. The rate of tax in respect of residential rental income shall be seven point ﬁve percent of the gross rental receipts". Reviewed. -/
theorem anchor_KeGlobal_rentTax : (KeGlobal.rentTax.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .rent, amount := 1000000 }] } []).map (·.due) = [75 * 1000000 / 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 362161), in force: Income Tax Act (Cap. 470), KRA official consolidation incl. Act No. 19 of 2026, Third Schedule Head B para 14: capital gains 15 %, final; point gain 2 000 000: "14. The rate of tax in respect of capital gains charged under section 3(2)(f) shall be ﬁfteen per cent which shall be a ﬁnal tax". Reviewed. -/
theorem anchor_KeGlobal_cgt : (KeGlobal.cgt.run [] { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 5000000, cost := 3000000 }] } []).map (·.due) = [15 * (5000000 - 3000000) / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_value_added_tax_act_2026_kra_official.pdf.txt (sha256 742f93e5915805e8, offset 30802), in force: Value Added Tax Act 2013, KRA official revised text 2026 (law/ke_value_added_tax_act_2026_kra_official.pdf.txt, saved by A10, not compared): s. 5 (2) (b) 16 %: "(2) The rate of tax shall be— (a) in the case of a zero-rated supply, zero per cent; or (aa) deleted by Act No. 4 of 2023, s. 30(a); (ab) deleted by Act No. 4 of 2023, s. 30(b); (b) in any other case, sixteen per cent of the taxable value". Reviewed. -/
theorem anchor_KeGlobal_keRate_a21 : KeGlobal.keRate .other "keOrdinaryDomestic" = some (16 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 351246), in force: Income Tax Act (Cap. 470), KRA official revised text 2026 (law/ke_income_tax_act_2026_kra_official.pdf.txt, saved by A1, not compared for these): Third Schedule Head B para 3 (a) fees 20 %, (b) royalty 20 %, (d) dividend 15 % (para 3 (e) (i) interest 15 %): "3. The non-resident tax rates shall be– (a) in respect of management or professional fees or training fees, consultancy, agency or contractual fee, twenty per cent of the gross sum payable: Provided that– (i) the rate applicable to any payments made by Special Economic Zone Enterprise, Developer or Operator to a non-resident person shall be 5% of the gross amount payable; (ii) the rate applicable ". Reviewed. -/
theorem anchor_KeGlobal_nonResident_a21 : KeGlobal.nonResident.rules.map (fun r => r.rateBp) = [15 * 100, 15 * 100, 20 * 100, 20 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 356424), in force: Income Tax Act (Cap. 470), KRA official revised text 2026 (law/ke_income_tax_act_2026_kra_official.pdf.txt, saved by A1, not compared for these): Third Schedule Head B para 5 (b) (ii) resident interest from other sources 15 %: "5. The resident withholding tax rates shall be– (a) in respect of a dividend, ﬁfteen per cent of the amount payable; (b) in respect of interest, discount or original issue discount arising from– (i) bearer instrument other than a Government bearer bond of at least two years duration, twenty-ﬁve per cent; (ii) Government Bearer Bond of at least two years duration and other sources, ﬁfteen per cent;". Reviewed. -/
theorem anchor_KeGlobal_intWht_a21 : ((KeGlobal.intWht.run [] KeGlobal.intWhtT []).map (·.due)) = [1000000 * 15 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 361258), in force: Income Tax Act (Cap. 470), KRA official revised text 2026 (law/ke_income_tax_act_2026_kra_official.pdf.txt, saved by A1, not compared for these): Third Schedule Head B para 9: 1.5 % of gross receipts: "9. The rate of turnover tax shall be one point ﬁve percent of the gross receipts". Reviewed. -/
theorem anchor_KeGlobal_totCharge_a21 : (KeGlobal.totCharge { id := "h", household := { id := "h" }, company := { turnover := 10000000 } }).due = 10000000 * 15 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_nssf_year4_notice_gaa_20261211.txt (sha256 7d9356ca7e881416, offset 996), in force: NSSF notice to employers, Year 4 (2026) contribution rates under the NSSF Act (Cap 258) Third Schedule, from February 2026 (gaa.go.ke PDF, law/ke_nssf_year4_notice_gaa_20261211.txt, saved by A8, not compared): LEL 9,000: "Lower Earning Limit (Tier 1) 9,000.00". Reviewed. -/
theorem anchor_KeGlobal_Y2026_Pit_nssfLEL4_a21 : KeGlobal.Y2026.Pit.nssfLEL4 = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_nssf_year4_notice_gaa_20261211.txt (sha256 7d9356ca7e881416, offset 1240), in force: NSSF notice to employers, Year 4 (2026) contribution rates under the NSSF Act (Cap 258) Third Schedule, from February 2026 (gaa.go.ke PDF, law/ke_nssf_year4_notice_gaa_20261211.txt, saved by A8, not compared): UEL 108,000: "Upper Earning Limit (Tier 2) 108,000.00". Reviewed. -/
theorem anchor_KeGlobal_Y2026_Pit_nssfUELYear4_a21 : KeGlobal.Y2026.Pit.nssfUELYear4 = 108000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 135898), in force: 2026: "a tax to be known as turnover tax shall be payable by any resident person whose turnover from business is more than one million shillings but does not exceed or is not expected to exceed twenty-ﬁve million shillings". Reviewed. -/
-- provenance: statute (ITA Cap. 470 s. 12C(1): turnover tax payable by a resident person "whose turnover from business is more than one million shillings but does not exceed or is not expected to exceed twenty-five million shillings"; totApplies uses these two named bounds with < and <=)
theorem anchor_KeGlobal_totApplies_o5 : KeGlobal.totTurnoverLower = 1000000 ∧ KeGlobal.totTurnoverUpper = 25000000 := by decide
