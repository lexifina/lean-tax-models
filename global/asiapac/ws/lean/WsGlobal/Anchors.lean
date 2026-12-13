import WsGlobal.Capital
import WsGlobal.Consumption
import WsGlobal.Corporate
import WsGlobal.Property

/-!
# WsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_ita2012_mjca_ed20241231.pdf.txt (sha256 50d1143e1d7348f9, offset 144691), in force: ITA 2012 Sch. 1 cl. (2): "The rate of income tax applicable to a company is 27%." Check profit 1,234,500 x 27 % = 333,315. Income Tax Act 2012, MJCA official edition as at 31 Dec 2024 (exchange/law/WS/Income_Tax_Act_2012.pdf, text layer law/ws_ita2012_mjca_ed20241231.pdf.txt); amendments after 2024-12-31 unread, carried to 2026: "(2) The rate of income tax applicable to a company is 27%.". Reviewed. -/
theorem anchor_O2_WsGlobal_Corporate_cit_doc : True := trivial
-- provenance: statute (ITA 2012 Sch. 1 cl. (2) 27 %; 1,234,500 x 27 % = 333,315)
#guard WsGlobal.Corporate.cit.citTax { profit := 1234500 } == 333315

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_ita2012_mjca_ed20241231.pdf.txt (sha256 50d1143e1d7348f9, offset 145144), in force: ITA 2012 Sch. 1 cl. (4)(b) and s. 96: non-resident withholding tax on interest, royalty, management fee, personal services fee 15 %. Check 12,340 x 15 % = 1,851 (interest, royalty, services). Income Tax Act 2012, MJCA official edition as at 31 Dec 2024 (exchange/law/WS/Income_Tax_Act_2012.pdf, text layer law/ws_ita2012_mjca_ed20241231.pdf.txt); amendments after 2024-12-31 unread, carried to 2026: "insurance premium covered by paragraph (a)), management fee, fee for personal (including professional) services, or natural resource amount, 15%.". Reviewed. -/
theorem anchor_O2_WsGlobal_Corporate_wht_doc : True := trivial
-- provenance: statute (ITA 2012 Sch. 1 cl. (4)(b) 15 %; 12,340 x 15 % = 1,851)
#guard WsGlobal.Corporate.wht.amount { kind := .interest, amount := 12340 } == 1851
#guard WsGlobal.Corporate.wht.amount { kind := .royalty, amount := 12340 } == 1851
#guard WsGlobal.Corporate.wht.amount { kind := .services, amount := 12340 } == 1851

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_ita2012_mjca_ed20241231.pdf.txt (sha256 50d1143e1d7348f9, offset 132606), in force: ITA 2012 s. 94: financial institution paying interest to a resident individual withholds 15 % (final under s. 104). Check interest 12,345 x 15 % = 1,851.75 -> 1,851. Income Tax Act 2012, MJCA official edition as at 31 Dec 2024 (exchange/law/WS/Income_Tax_Act_2012.pdf, text layer law/ws_ita2012_mjca_ed20241231.pdf.txt); amendments after 2024-12-31 unread, carried to 2026: "94. Withholding of tax from interest – Subject to section 97, a licensed financial institution paying interest to a resident individual must withhold tax from the gross amount of the interest at the rate of 15%.". Reviewed. -/
theorem anchor_O2_WsGlobal_Capital_fam0_doc : True := trivial
-- provenance: statute (ITA 2012 s. 94 15 %; 12,345 x 15 % = 1,851.75 -> 1,851)
#guard (WsGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .interest, amount := 12345 }] } []).map (·.due) == [1851]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_vagst2015.pdf.txt (sha256 e1886f332380e72a, offset 20387), in force: VAGST Act 2015 s. 8(3)(b): "in any other case, 15%"; registration threshold s. 9(2) "at least $130,000" (same file, line 529). Check price incl. GST 12,351 -> 12,351 x 15/115 = 1,611. VAGST Act 2015 (law/ws_vagst2015.pdf, text layer law/ws_vagst2015.pdf.txt; assent and commencement 5 Nov 2015); later amendments unread, carried to 2026: "(a) for a taxable supply that is a zero-rated supply, zero percent; or (b) in any other case, 15%.". Reviewed. -/
theorem anchor_O2_WsGlobal_Consumption_vat_doc : True := trivial
-- provenance: statute (VAGST Act 2015 s. 8(3)(b) 15 %; 12,351 x 15/115 = 1,611.0; s. 9(2) threshold 130,000)
#guard WsGlobal.Consumption.vat.embedded { good := .clothing, amount := 12351 } == 1611
#guard WsGlobal.Consumption.vat.standard == 1500 && WsGlobal.Consumption.vat.threshold == 130000

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_excise_tax_rate_amendment_act_2023_ocr.txt (sha256 c806b7a3039991f5, offset 1379), in force: 2402.2000 cigarettes: columns 5 and 6 substitute "$282.82" (1 July 2024) and "$296.96" (1 July 2025) per 1000 sticks; 2026: 296.96. Check quantity 123,456,789 (model unit) x 29,696/100,000,000 = 36,661.7 -> 36,661. Excise Tax Rate Amendment Act 2023 (No. 5), OCR text law/ws_excise_tax_rate_amendment_act_2023_ocr.txt of law/ws_excise_tax_rate_amendment_act_2023.pdf; column 6 in force from 1 July 2025, so in force for 2026: "2402.2000 | Cigarettes $256.52 per | for “$256.52” | for “$269.35” | for "$282.82" containing 1000 sticks substitute substitute substitute tobacco "$269.35" "$282.82" “$296.96"". Reviewed. -/
theorem anchor_O2_WsGlobal_Consumption_cigaretteRules_doc : True := trivial
-- provenance: statute (Excise Tax Rate Amendment Act 2023 Sch. 2402.2000 col. 6 $296.96 per 1000; 123,456,789 x 296.96 / 1e6 = 36,661.7 -> 36,661)
#guard WsGlobal.Consumption.dx 2026 { good := .cigarettes, amount := 0, quantity := 123456789 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 2)) } == [36661]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_excise_tax_rate_amendment_act_2023_ocr.txt (sha256 c806b7a3039991f5, offset 1172), in force: 2402.1000 cigars, cheroots and cigarillos: column 6 "$296.96" per 1000 sticks from 1 July 2025 (column 5 $282.82). Cigar rule literals 28282/29696 are the same text values; exercised through tobaccoSelectors with sub "cigar". Excise Tax Rate Amendment Act 2023 (No. 5), OCR text law/ws_excise_tax_rate_amendment_act_2023_ocr.txt of law/ws_excise_tax_rate_amendment_act_2023.pdf; column 6 in force from 1 July 2025, so in force for 2026: "2402.1000 | Cigars, $256.52 per | for “$256.52” | for “$269.35” | for “$282.82” Cherrots and | 1000 sticks substitute substitute substitute cigarillos “$269.35” "$282.82" “$296.96”". Reviewed. -/
theorem anchor_O2_WsGlobal_Consumption_cigarRules_doc : True := trivial
-- provenance: statute (Excise Tax Rate Amendment Act 2023 Sch. 2402.1000 col. 6 $296.96 per 1000; 123,456,789 x 296.96 / 1e6 = 36,661.7 -> 36,661)
#guard WsGlobal.Consumption.dx 2026 { good := .other, amount := 0, quantity := 123456789 } { sub := "cigar", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 2)) } == [36661]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_excise_tax_rate_amendment_act_2023_ocr.txt (sha256 c806b7a3039991f5, offset 1556), in force: 2403.1010 twist or stick tobacco per kg: columns 5 and 6 "$301.12" (1 July 2024) and "$316.18" (1 July 2025); the same column 6 figure for 2403.1090/1910/1920 etc. Check 1,234,567 g x 316.18 / 1000 = 390,345.39 -> 390,345. Excise Tax Rate Amendment Act 2023 (No. 5), OCR text law/ws_excise_tax_rate_amendment_act_2023_ocr.txt of law/ws_excise_tax_rate_amendment_act_2023.pdf; column 6 in force from 1 July 2025, so in force for 2026: "2403.1010 | Twist or Stick | $273.12 for “$273.12” | for “$286.78” | for "$301.12" Tobacco per kg substitute substitute substitute “$286.78” “$301.12” “$316.18”". Reviewed. -/
theorem anchor_O2_WsGlobal_Consumption_tobaccoMassRates_doc : True := trivial
-- provenance: statute (Excise Tax Rate Amendment Act 2023 Sch. 2403.1010 col. 6 $316.18 per kg; 1,234.567 kg x 316.18 = 390,345.39 -> 390,345)
#guard WsGlobal.Consumption.dx 2026 { good := .other, amount := 0 } { massG := 1234567, sub := "stickTobacco", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 2)) } == [390345]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_sdo1932_paclii_wb20250117.rtf.txt (sha256 7c54f2b8bda2eefe, offset 56968), in force: SDO 1932 Schedule item 10 (conveyances): 1 % to 50,000; $500 + 2 % above 50,000; $1,500 + 3 % above 100,000; $4,500 + 4 % above 200,000. Check 234,575: 4,500 + 4 % x 34,575 = 4,500 + 1,383 = 5,883; 87,650: 500 + 2 % x 37,650 = 1,253. Stamp Duty Ordinance 1932 Schedule item 10 as replaced by the Stamp Duty Amendment Act 2012 (from 2 April 2012), official revised version as at 31 Dec 2018 (law/ws_sdo1932_paclii_wb20250117.rtf, RTF control words stripped in law/ws_sdo1932_paclii_wb20250117.rtf.txt); later amendments unread, carried to 2026: "1% of the property value $500 plus 2% of the excess above $50,000 $1,500 plus 3% of the excess above $100,000 $4,500 plus 4% of the excess above $200,000". Reviewed. -/
theorem anchor_O2_WsGlobal_Property_duty0_doc : True := trivial
-- provenance: statute (SDO 1932 Sch. item 10; 234,575 -> 4,500 + 1,383 = 5,883; 87,650 -> 500 + 753 = 1,253)
#guard WsGlobal.Property.duty0.amount { kind := .home, price := 234575 } == 5883
#guard WsGlobal.Property.duty0.amount { kind := .land, price := 87650 } == 1253

-- O2B pin (probe survivor Main.lean line 12: the registration threshold now reads WsGlobal.Consumption.vat.threshold, anchored above)
-- provenance: statute (VAGST Act 2015 s. 9(2) "The registration threshold is at least $130,000."; turnover 130,000 is not above it, 130,001 is)
#guard WsGlobal.Consumption.vat.threshold == 130000
