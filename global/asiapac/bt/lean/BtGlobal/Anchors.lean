import BtGlobal.Social
import BtGlobal.Y2026.Capital
import BtGlobal.Y2026.Consumption
import BtGlobal.Y2026.Corporate
import BtGlobal.Y2026.Gst

/-!
# BtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2025_drc_20261211.txt (sha256 ee346deeac7553fe, offset 633616), in force: Income Tax Act of Bhutan 2025 Schedule 1 para 4: companies 22 %: "Rate for companies 4. The taxable income of a company for an Income Year is taxed at 22 per cent.". Reviewed. -/
theorem anchor_BtGlobal_Y2026_Corporate_cit26 : BtGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 189885), in force: Excise Tax Act of Bhutan 2025 Schedule 1 (DRC PDF): 2202.10.20 27 %, 2202.91.00 / 2202.99.20 / 2202.99.90 50 %, 2202.99.10 0 %: "2202.10.20 Aerated waters, containing added LTR 27% sugar or other sweetening matter or flavoured Other: 2202.91.00 Non-alcoholic beer LTR 50% 2202.99 Other: 2202.99.10 Ice coffee LTR 0% 2202.99.20 All kinds of energy drinks LTR 50% The Excise Tax Act of Bhutan 2025 68 2202.99.90 Other LTR 50%". Reviewed. -/
theorem anchor_BtGlobal_Y2026_beverageRate26 : ["22021020", "22029100", "22029910", "22029920", "22029990"].map BtGlobal.Y2026.beverageRate26 = [some 2700, some 5000, some 0, some 5000, some 5000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 190206), in force: Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1: beer / wine / spirits Nu. 1 200 per litre of pure alcohol: "2203.00.00 Beer made from malt LTR Nu.1200 per litre of pure alcohol content 22.04 Wine of fresh grapes, including fortified wines; grapes must other than that of heading 20.09 2204.10.00 Sparkling wine LTR Nu.1200 per litre of pure alcohol content". Reviewed. -/
theorem anchor_BtGlobal_Y2026_exciseRules26 : (BtGlobal.Y2026.exciseRules26.take 3).map (·.perUnitNum) = [1200, 1200, 1200] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 193205), in force: Excise Tax Act of Bhutan 2025 Schedule 1 (DRC PDF): 2402.10.00 Nu 40, 2402.90.00 Nu 10, 2403.19.20 (biri) Nu 10 per item: "2402.10.00 Cigars, cheroots and cigarillos, con- NMB Nu. 40 taining tobacco 2402.20.00 Cigarettes containing tobacco NMB Nu.10 2402.90.00 Other NMB Nu.10 24.03 Other manufactured tobacco and manufactured tobacco substitutes; “homogenised” or “reconstituted” tobacco; tobacco extracts and essences The Excise Tax Act of Bhutan 2025 70 Smoking tobacco, whether or not containing tobacco substitutes in ". Reviewed. -/
theorem anchor_BtGlobal_Y2026_tobaccoCountRate26 : ["24021000", "24029000", "24031920"].map BtGlobal.Y2026.tobaccoCountRate26 = [some 40, some 10, some 10] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 193621), in force: Excise Tax Act of Bhutan 2025 Schedule 1: 2403.11 / 2403.19.10 / 2403.19.90 / 2403.99.90 Nu 10 000 per kg; 2403.91 / 2403.99.10-40 Nu 1 500 per kg: "2403.11.00 Water pipe tobacco specified in sub- KGM Nu. 10000 heading note 1 to this chapter 2403.19 Other 2403.19.10 Pipe tobacco KGM Nu. 10000 2403.19.20 Biri NMB Nu.10 2403.19.90 Other KGM Nu. 10000 Other: 2403.91.00 “homogenised” or “reconstituted” to- KGM Nu.1500 bacco 2403.99 Other 2403.99.10 Chewing tobacco (khani) KGM Nu.1500 2403.99.20 Jarda scented tobacco KGM Nu.1500 2403.99.30 Snuff KG". Reviewed. -/
theorem anchor_BtGlobal_Y2026_tobaccoMassRate26 : ["24031100", "24031910", "24031990", "24039100", "24039910", "24039920", "24039930", "24039940", "24039990"].map BtGlobal.Y2026.tobaccoMassRate26 = [some 10000, some 10000, some 10000, some 1500, some 1500, some 1500, some 1500, some 1500, some 10000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 199887), in force: Excise Tax Act of Bhutan 2025 Schedule 1 heading 87.03 (36 codes); rates parsed from the text by a parser and the six rows the parser missed read by hand: "8703.10.10 Electrically operated NMB 0% 8703.10.20 With a hybrid power system NMB 23% 8703.10.90 Other NMB 63% Other vehicles, with only a spark- ignition internal combustion piston engine: 8703.21.00 Of a cylinder capacity not exceeding NMB 36% 1,000 cc 8703.22.10 Of a cylinder capacity exceeding NMB 36% 1,000 cc but not exceeding 1,200 cc 8703.22.90 Of a cylinder capacity exceeding NMB 54% 1,200". Reviewed. -/
theorem anchor_BtGlobal_Y2026_passengerRate26 : ["87031010", "87031020", "87031090", "87032100", "87032210", "87032290", "87032310", "87032340", "87032400", "87033100", "87033210", "87033220", "87033310", "87033320", "87034010", "87034020", "87034030", "87034040", "87034050", "87035010", "87035020", "87035030", "87035040", "87035050", "87036010", "87036020", "87036030", "87036040", "87036050", "87037010", "87037020", "87037030", "87037040", "87037050", "87038000", "87039000"].map BtGlobal.Y2026.passengerRate26 = [some 0, some 2300, some 6300, some 3600, some 3600, some 5400, some 5900, some 6800, some 7700, some 5400, some 6300, some 7700, some 8100, some 9000, some 500, some 500, some 900, some 1400, some 1800, some 500, some 500, some 900, some 1400, some 1800, some 500, some 500, some 900, some 1400, some 1800, some 500, some 500, some 900, some 1400, some 1800, some 0, some 6300] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_excise_tax_act_2025.txt (sha256 b8857035ba97306f, offset 198090), in force: Excise Tax Act of Bhutan 2025 Schedule 1 headings 87.01-87.06 and 87.11 (50 codes); rates parsed from the text by a parser and the six rows the parser missed read by hand: "87.01 Tractors (other than tractors of heading 87.09). 8701.10.00 - Single axle tractors NMB 0% Road tractors for semi-trailers: 8701.21.00 With only compression-ignition in- NMB 0% ternal com- bustion piston engine (diesel or semi-diesel) 8701.22.00 With both compression-ignition in- NMB 0% ternal com- bustion piston engine (diesel or semi-diesel) and electric motor as motors for propulsion 8701.". Reviewed. -/
theorem anchor_BtGlobal_Y2026_transportRate26 : ["87021000", "87022000", "87023000", "87024000", "87029000", "87041000", "87042100", "87042200", "87042300", "87043100", "87043200", "87044100", "87044200", "87044300", "87045100", "87045200", "87046000", "87049000", "87011000", "87012100", "87012200", "87012300", "87012400", "87012900", "87013000", "87019100", "87019200", "87019300", "87019400", "87019500", "87051000", "87052000", "87053000", "87054000", "87059000", "87060010", "87060020", "87060030", "87060040", "87060050", "87091100", "87091900", "87111000", "87112000", "87113000", "87114000", "87115000", "87116000", "87119020", "87119090"].map BtGlobal.Y2026.transportRate26 = [some 900, some 500, some 500, some 0, some 900, some 900, some 500, some 900, some 900, some 500, some 900, some 500, some 500, some 500, some 500, some 500, some 0, some 900, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 500, some 500, some 0, some 500, some 500, some 500, some 500, some 1800, some 900, some 500, some 0, some 500, some 900, some 900, some 2300, some 2700, some 4500, some 0, some 900, some 4500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_drc_notif_20251216_ita2025.txt (sha256 ba34f1f9682bb10b, offset 2546), in force: DRC public notification 16.12.2025 on the Income Tax Act of Bhutan 2025 (Chapter 11), para 2 TDS table items 2-5; operative 1 January 2026: "Service fees and contractual 2% for residents​ income 5% for non-residents Government, Royalty income 5% for resident and 3 Semi-Government, Company, non-residents Business, Non-Government Rental income 5% for resident and non-resident Organisations (NGO’s), and Persons/Individuals Other investment income 5% for resident and (other than interest and non-residents dividend) 4 Financial Institutions". Reviewed.B. -/
theorem anchor_BtGlobal_Y2026_Corporate_wht26 : BtGlobal.Y2026.Corporate.wht26.rules.map (·.rateBp) = [10 * 100, 10 * 100, 5 * 100, 5 * 100, 5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_gst_act2020_consol_drc.txt (sha256 270925caa93a7178, offset 143961), in force: GST Act of Bhutan 2020 as amended by the GST (Amendment) Act of Bhutan 2025 (DRC consolidation), Schedule I para 1 and Schedule II para 1; in force 1 January 2026: "imports of goods and services shall be 5%. [Amended by section 67 of the GST (Amendment) Act of Bhutan 2025] SCHEDULE II GST REGISTRATION THRESHOLD Paragraph Description No. 1. The registration turnover threshold shall be Ngultrum 5,000,000 per annum" -- text 5 x 100 = 500. Reviewed.B. -/
theorem anchor_BtGlobal_Y2026_Gst_gst_standard : (BtGlobal.Y2026.Gst.gst.standard) = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_gst_act2020_consol_drc.txt (sha256 270925caa93a7178, offset 143961), in force: GST Act of Bhutan 2020 as amended by the GST (Amendment) Act of Bhutan 2025 (DRC consolidation), Schedule I para 1 and Schedule II para 1; in force 1 January 2026: "imports of goods and services shall be 5%. [Amended by section 67 of the GST (Amendment) Act of Bhutan 2025] SCHEDULE II GST REGISTRATION THRESHOLD Paragraph Description No. 1. The registration turnover threshold shall be Ngultrum 5,000,000 per annum" -- text 5000000 x 1 = 5000000. Reviewed.B. -/
theorem anchor_BtGlobal_Y2026_Gst_gst_threshold : (BtGlobal.Y2026.Gst.gst.threshold) = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bt_reg_working_conditions2022_moice.txt (sha256 adc9e53f4e22718a, offset 79721), in force: Regulation on Working Conditions 2022 s.225 (MoICE), commenced 1 January 2022, no later amendment found; applies 2026: "225. The employer and employee shall each contribute a minimum of 5% of an employee’s monthly basic wage to the credit of an employee’s provident fund account.". Reviewed.B. -/
theorem anchor_BtGlobal_Social_employerPf : BtGlobal.Social.employerPf { id := "a", adults := [{ wages := 1234567 }] } 0 = 61728 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2025_drc_20261211.txt (sha256 ee346deeac7553fe, offset 643235), in force: Income Tax Act of Bhutan 2025, Schedule 3 para 9; in force 1 January 2026: "9. Dividend received up to Nu. 300,000.00 by an individual not being a business in an Income Year." -- text 300000 x 1 = 300000. Reviewed.B. -/
theorem anchor_BtGlobal_Y2026_Capital_dividendExempt : BtGlobal.Y2026.Capital.dividendExempt = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2025_drc_20261211.txt (sha256 ee346deeac7553fe, offset 643108), in force: Income Tax Act of Bhutan 2025, Schedule 3 para 8; in force 1 January 2026: "8. Income from interest received from fixed deposit up to Nu. 400,000 in an Income Year by an individual not being a business." -- text 400000 x 1 = 400000. Reviewed.B. -/
theorem anchor_BtGlobal_Y2026_Capital_interestExempt : BtGlobal.Y2026.Capital.interestExempt = 400000 := by decide
