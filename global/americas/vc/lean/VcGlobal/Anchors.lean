import VcGlobal.Consumption
import VcGlobal.Corporate
import VcGlobal.F2Property16
import VcGlobal.MF
import VcGlobal.Transfers
import VcGlobal.Y2026.Model
import VcGlobal.Y2026.Social

/-!
# VcGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_employers_guide.txt (sha256 2b098c42e3527767, offset 2448), in force: NIS St Vincent and the Grenadines, Employers guide (nissvg.org/employers-guide, fetched 21.11.2026): total 14 %, employee 6.5 %, employer 7.5 %, insurable earnings up to $62, 400.00 a year (.txt derived): "Currently, the total rate of contribution is 14% of insurable earnings. Of this total rate, the employee pays 6.5% and the employer pays 7.5%. Insurable earnings will correspond to all earnings up to $62, 400.00 per year or $5,200 per month or $1,200 per week.". Reviewed. -/
theorem anchor_VcGlobal_Y2026_Social_nis26 : VcGlobal.Y2026.Social.nis26.sched = TaxKernel.Schedule.flat (75 * 10) ∧ VcGlobal.Y2026.Social.nis26.ceiling = 62400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ird_taxes_live_20261211.html (sha256 de36743e4f7d5cae, offset 21183), in force: IRD St Vincent and the Grenadines 'Taxes' page, live copy fetched 11.12.2026 from the laptop (same bytes as an archived copy 25.4.2025 copy): VAT standard 16 %, accommodation 11 %: "<h3>What is the current rate?</h3> <ul> <li>Standard Rated - 16%</li> <li>Accommodation (Rooms) - 11%</li>". Reviewed. -/
theorem anchor_VcGlobal_Consumption_vat : VcGlobal.Consumption.vat.standard = 16 * 100 ∧ VcGlobal.Consumption.vat.reduced = 11 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/finance_act_10_2023.ocr.txt (sha256 ec3bd5bd1b2410b5, offset 5022), in force: Finance Act No. 10 of 2023 s. 8 (b)(ii), amending Income Tax Act Cap. 435 Fifth Sched. item 2: company rate 30 % -> 28 % (passed 13.7.2023). Still the current rate in 2026: IRD live page ird.gov.vc/index.php/taxes fetched 11.12.2026 (law/ird_taxes_live_20261211.html) "What is the current rate? Twenty-Eight percent (28%)" under CIT.: "in item 2, the words “On the chargeable income of a company on every dollar thereof........... 30%” and substituting “On the chargeable income ofa company on every dollar thereof.......... 28%.”". Reviewed. -/
-- provenance: statute (Finance Act No. 10 of 2023 s. 8 (b)(ii): 28 % on every dollar)
theorem anchor_VcGlobal_Corporate_regime_o6 : VcGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (28 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stamp_act_cap440_schedule02.md (sha256 3aa287a11f9a8231, offset 9005), in force: Stamp Act Cap. 440 Schedule, item "Conveyance or transfer on sale of any property, real or personal ...", Revised Edition Issue 1/2009 (lexifina mirror, blob cf840233). Amendments after 2009 not checked: no later text held; carried to 2026. Conditions: modelled = 10 % of value split 5 % transferor / 5 % transferee; not modelled = Registrar open-market valuation (2), voluntary-disposition and family exemptions.: "(1) The stamp duty shall be ten per cent of the value of the consideration or transfer on sale, of which five per cent shall be paid by the trans- feror and five per cent by the transferee.". Reviewed. -/
-- provenance: statute (Stamp Act Cap. 440 Schedule, conveyance on sale: 5 % transferor + 5 % transferee)
theorem anchor_VcGlobal_F2Property16_transfers26_o6 : VcGlobal.F2Property16.transfers26.map (fun t => (t.rate.bands.map (·.rateNum), t.rate.rateDen)) = [([1], 100 / 5), ([1], 100 / 5)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ird_property_tax_rates_live_20261212.html (sha256 09ad20629135b74e, offset 16925), in force: IRD St Vincent and the Grenadines, "Property Tax Rates" page fetched live 12.12.2026 (ird.gov.vc/index.php/rates/property-tax-rates, copyright 2026): urban land and buildings 0.08 %, "Properties Values $50,000 or less 10.00 p.a". National tax. Not modelled: the 0.04 % agricultural / hotel / factory rows and the rural vacant-land row (need parcel use).: "<td>Urban District - Land</td> <td>0.08%</td> </tr> <tr> <td>Urban District - Building</td> <td>0.08%</td>". Reviewed. -/
-- provenance: statute (IRD property tax rates 2026: 0.08 %, $10 p.a. at $50,000 or less)
theorem anchor_VcGlobal_Transfers_propTax_o6 : VcGlobal.Transfers.propTax 50000 = 10 ∧ VcGlobal.Transfers.propTax 1234567 = 1234567 * 8 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ird_taxes_live_20261211.html (sha256 de36743e4f7d5cae, offset 20768), in force: IRD SVG Taxes page fetched live 11.12.2026 (current, national VAT registration threshold for 2026). Conditions: modelled = annual sales threshold; not modelled = promoters of public entertainment and other listed registrants.: "All relevant businesses grossing in sales of $300,000.00 XCD annually." -- text 300000 x 1 = 300000. Reviewed. -/
theorem anchor_VcGlobal_Consumption_vatThreshold : VcGlobal.Consumption.vatThreshold = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_employers_guide.txt (sha256 2b098c42e3527767, offset 2591), in force: NIS SVG Employers' Guide (live copy held; employee 6.5 % in force 1.1.2026): annual insurable ceiling for 2026, national.: "Insurable earnings will correspond to all earnings up to $62, 400.00 per year" -- text 62400 x 1 = 62400. Reviewed. -/
theorem anchor_VcGlobal_Y2026_nisCeiling26 : VcGlobal.Y2026.nisCeiling26 = 62400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_cap435_schedule-05.md (sha256 b5a3f03ab549991e, offset 417), in force: Income Tax Act Cap. 435 Fifth Schedule (1) (individuals), Revised Edition 2009 (lexifina mirror, blob cf840233); band amended for 2023+ only in the 10,001-30,000 rate (Finance Act No. 10 of 2023 s. 8 (b)); no later amendment held; in force for 2026 (national).: "On the first – $5,000" -- text 5000 x 1 = 5000. Reviewed. -/
theorem anchor_VcGlobal_MF_pitBand1 : VcGlobal.MF.pitBand1 = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_cap435_schedule-05.md (sha256 b5a3f03ab549991e, offset 522), in force: Income Tax Act Cap. 435 Fifth Schedule (1) (individuals), Revised Edition 2009 (lexifina mirror, blob cf840233); band amended for 2023+ only in the 10,001-30,000 rate (Finance Act No. 10 of 2023 s. 8 (b)); no later amendment held; in force for 2026 (national).: "On $5,001 – $10,000" -- text 10000 x 1 = 10000. Reviewed. -/
theorem anchor_VcGlobal_MF_pitBand2 : VcGlobal.MF.pitBand2 = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_cap435_schedule-05.md (sha256 b5a3f03ab549991e, offset 417), in force: Income Tax Act Cap. 435 Fifth Schedule (1) (individuals), Revised Edition 2009 (lexifina mirror, blob cf840233); band amended for 2023+ only in the 10,001-30,000 rate (Finance Act No. 10 of 2023 s. 8 (b)); no later amendment held; in force for 2026 (national).: "On the first – $5,000 .............................................................................. 10%" -- text 10 x 100 = 1000. Reviewed. -/
theorem anchor_VcGlobal_MF_pitRate1 : VcGlobal.MF.pitRate1 = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_cap435_schedule-05.md (sha256 b5a3f03ab549991e, offset 522), in force: Income Tax Act Cap. 435 Fifth Schedule (1) (individuals), Revised Edition 2009 (lexifina mirror, blob cf840233); band amended for 2023+ only in the 10,001-30,000 rate (Finance Act No. 10 of 2023 s. 8 (b)); no later amendment held; in force for 2026 (national).: "On $5,001 – $10,000 ............................................................................. 20%" -- text 20 x 100 = 2000. Reviewed. -/
theorem anchor_VcGlobal_MF_pitRate2 : VcGlobal.MF.pitRate2 = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/finance_act_10_2023.ocr.txt (sha256 ec3bd5bd1b2410b5, offset 4984), in force: Finance Act No. 10 of 2023 s. 8 (b) (i) (passed 13.7.2023, from income year 2023), amending the Fifth Schedule item 1: 28 %; no later amendment held; in force for 2026 (national). The model applies 28 % to all chargeable income above 10,000 (the 30,001+ band of the schedule is not separated).: "On $10, 001 - $30,000.......28%" -- text 28 x 100 = 2800. Reviewed. -/
theorem anchor_VcGlobal_MF_pitRate3 : VcGlobal.MF.pitRate3 = 2800 := by decide
