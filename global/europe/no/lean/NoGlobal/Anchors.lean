import NoGlobal.Consumption
import NoGlobal.Corporate
import NoGlobal.Y2026.Engangs
import NoGlobal.Y2026.Pit.Person
import NoGlobal.Y2026.Pit.Years
import NoGlobal.Y2026.Wealth

/-!
# NoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 6589), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-1: "trinnskatt til staten med - 1,7 pst. for den delen av inntekten som overstiger 226 100 kroner, - 4,0 pst. for den delen av inntekten som overstiger 318 300 kroner, - 13,7 pst. for den delen av inntekten som overstiger 725 050 kroner, - 16,8 pst. for den delen av inntekten som overstiger 980 100 kroner, og - 17,8 pst. for den delen av inntekten som overstiger 1 467 200 kroner". Reviewed. -/
theorem anchor_NOTax26_yp2026_trinn : NOTax26.yp2026.trinn = TaxKernel.Schedule.ofList [(0, 0), (226100, 170), (318300, 400), (725050, 1370), (980100, 1680), (1467200, 1780)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 7797), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-2: "For personlig skattepliktig og dødsbo ellers: 8,25 pst.". Reviewed. -/
theorem anchor_NOTax26_yp2026_felles : NOTax26.yp2026.felles = 825 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 11775), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-8 (maxima, used for Oslo): "Den fylkeskommunale inntektsskattøren for personlige skattytere og dødsbo skal være maksimum 2,40 pst. Den kommunale inntektsskattøren for personlige skattytere og dødsbo skal være maksimum 11,35 pst.". Reviewed. -/
theorem anchor_NOTax26_yp2026_kommune : NOTax26.yp2026.fylke = 240 ∧ NOTax26.yp2026.kommune = 1135 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 15473), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-1: "Minstefradrag i lønnsinntekt mv. etter skatteloven § 6-32 første ledd bokstav a skal ikke settes høyere enn 95 700 kroner. Minstefradrag i pensjonsinntekt etter skatteloven § 6-32 første ledd bokstav b skal ikke settes høyere enn 75 400 kroner.". Reviewed. -/
theorem anchor_NOTax26_yp2026_minst : NOTax26.yp2026.minstMax = 95700 ∧ NOTax26.yp2026.minstPensionMax = 75400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16307), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-3: "Fradrag etter skatteloven § 15-4 er 114 540 kroner i klasse 1". Reviewed. -/
theorem anchor_NOTax26_yp2026_pf : NOTax26.yp2026.pf = 114540 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16495), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-4: "skal være 163 750 kroner for enslige og 151 350 kroner for hver ektefelle". Reviewed. -/
theorem anchor_NOTax26_yp2026_sb : NOTax26.yp2026.sbSingle = 163750 ∧ NOTax26.yp2026.sbSpouse = 151350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 16781), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 6-5 (taper rates 19,1 % / 6 % from skatteloven § 16-1, not printed here): "Fradraget som nevnt i skatteloven § 16-1 første ledd skal være 39 100 kroner. Beløpsgrensene som nevnt i skatteloven § 16-1 tredje ledd skal være 294 200 kroner i trinn 1 og 437 100 kroner i trinn 2.". Reviewed. -/
theorem anchor_NOTax26_yp2026_pc : NOTax26.yp2026.pcFull = 39100 ∧ NOTax26.yp2026.pcTaper = TaxKernel.Schedule.ofList [(0, 0), (294200, 1910), (437100, 600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_folketrygd2026_20261211.txt (sha256 5a1658ccb5a83394, offset 16650), in force: Stortingsvedtak om fastsetting av avgifter mv. til folketrygden for 2026 (FOR-2025-12-18-2748), Lovdata, §§ 6-8: "beregnes trygdeavgift med 5,1 pst. 🔗 Del paragraf § 7. Trygdeavgift av lønnsinntekt mv. Av lønnsinntekt og annen personinntekt som nevnt i folketrygdloven § 23-3 annet ledd nr. 2 , beregnes trygdeavgift med 7,6 pst. 🔗 Del paragraf § 8. Trygdeavgift av næringsinntekt mv. Av næringsinntekt og annen personinntekt som nevnt i folketrygdloven § 23-3 annet ledd nr. 3 , beregnes trygdeavgift med 10,8 pst". Reviewed. -/
theorem anchor_NOTax26_yp2026_ta : NOTax26.yp2026.taLow = 510 ∧ NOTax26.yp2026.taMid = 760 ∧ NOTax26.yp2026.taHigh = 1080 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 8453), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, as amended by FOR-2026-06-19-1243), Lovdata, § 3-3 (company income tax 2026; the def cites the 2025 resolution, same rate): "Selskaper og innretninger som nevnt i skatteloven § 2-36 annet ledd , svarer skatt til staten med 22 pst. av inntekten". Reviewed. -/
theorem anchor_NoGlobal_Corporate_cit : NoGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_mva2026_20261211.txt (sha256 3cec2bad467a7d37, offset 1805), in force: Stortingsvedtak om merverdiavgift for 2026 (FOR-2025-12-18-2752), §§ 2-4 (12 % in § 4); the def cites the 2025 resolution, same rates: "§ 2. Alminnelig sats Merverdiavgift beregnes med 25 pst. av avgiftspliktig omsetning, uttak og innførsel når ikke redusert sats skal anvendes etter bestemmelsene nedenfor. 🔗 Del paragraf § 3. Redusert sats med 15 pst. Merverdiavgift beregnes med 15 pst. av omsetning, uttak og innførsel av næringsmidler". Reviewed. -/
theorem anchor_NoGlobal_Consumption_vat : NoGlobal.Consumption.vat.standard = 2500 ∧ NoGlobal.Consumption.vat.reduced = 1500 ∧ NoGlobal.Consumption.vat.reduced2 = 1200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ftrl_23-3_20261211.txt (sha256 29e880ce1b9a1a14, offset 37591), in force: Folketrygdloven § 23-3 (4), Lovdata current text (read 2026-12-11), in force for 2026: "Det skal ikke betales avgift når inntekten er inntil 99 650 kroner. Avgiften må ikke utgjøre mer enn 25 prosent av den del av inntekten som overstiger 99 650 kroner.". Reviewed. -/
theorem anchor_NOTax26_yp2026_taFloor : NOTax26.yp2026.taFloor = 99650 ∧ NOTax26.taCapRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ftrl_23-3_20261211.txt (sha256 29e880ce1b9a1a14, offset 36319), in force: folketrygdloven § 23-3 (2) nr. 1 c (Lovdata, fetched 11 Dec 2026 by A1), in force 2026: "c. personinntekt for personer under 17 år eller over 69 år.". Reviewed. -/
theorem anchor_NOTax26_lowRateAge : NOTax26.lowRateAge 16 = true ∧ NOTax26.lowRateAge 17 = false ∧ NOTax26.lowRateAge 69 = false ∧ NOTax26.lowRateAge 70 = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 4630), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, Lovdata, A1), § 2-1 (stat) with § 2-2 (kommune, maksimum 0,35 pst.): "svarer formuesskatt til staten av den delen av skattyterens samlede antatte formue som overstiger 1 900 000 kroner. Satsen skal være 0,65 pst. for formue inntil 21 500 000 kroner og 0,75 pst. for den delen av formuen som overstiger 21 500 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_formue26 : NoGlobal.Y2026.Wealth.formue26.allowance = 1900000 ∧ NoGlobal.Y2026.Wealth.formue26.sched = TaxKernel.Schedule.ofList [(0, 65 + 35), (21500000 - 1900000, 75 + 35)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 5197), in force: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, Lovdata, A1), § 2-1 (stat) with § 2-2 (kommune, maksimum 0,35 pst.) (spouses taxed jointly): "svarer formuesskatt til staten av den delen av ektefellenes samlede antatte formue som overstiger 3 800 000 kroner. Satsen skal være 0,65 pst. for formue inntil 43 000 000 kroner og 0,75 pst. for den delen av formuen som overstiger 43 000 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_formue26For : (NoGlobal.Y2026.Wealth.formue26For true).allowance = 3800000 ∧ (NoGlobal.Y2026.Wealth.formue26For true).sched = TaxKernel.Schedule.ofList [(0, 65 + 35), (43000000 - 3800000, 75 + 35)] ∧ (NoGlobal.Y2026.Wealth.formue26For false).allowance = 1900000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sktl_4-10_20261211.txt (sha256 54c09b4f086e74da, offset 24264), in force: skatteloven § 4-10 (2) as amended by LOV-2026-06-23-66 (Lovdata current text): 25 % and 70 % above 14 000 000: "Prosentandelen skal likevel være 70 for den delen av den beregnede eller dokumenterte omsetningsverdien som overstiger 14 000 000 kroner.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Wealth_primaerbolig : NoGlobal.Y2026.Wealth.primaerbolig 10000000 = 2500000 ∧ NoGlobal.Y2026.Wealth.primaerbolig 14000000 = 3500000 ∧ NoGlobal.Y2026.Wealth.primaerbolig 20000000 = 3500000 + 4200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_engangs2026_20261211.txt (sha256 63e274a9b41376f6, offset 2452), in force: Stortingsvedtak om engangsavgift på motorvogner mv. 2026 (FOR-2025-12-18-2755, Lovdata), § 2: "betales avgift med 12,71 kroner per kg for den delen av egenvekten som overstiger 500 kg.". Reviewed. -/
theorem anchor_NoGlobal_Y2026_Engangs_eng26 : NoGlobal.Y2026.Engangs.eng26.map (fun r => r.parts.map (fun p => (p.2.steps, p.2.den))) = [[([(500, 1271)], 100)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stv_skatt2026_20261211.txt (sha256 1936d1a094f2e9be, offset 10117), in force: Stortingets skattevedtak for inntektsåret 2026 § 3-5 (lovdata): "Av aksjeutbytte som utdeles til aksjonær som er hjemmehørende i utlandet, svares skatt til staten med 25 pst. eller i tilfelle den sats som følger av skatteavtale med fremmed stat.". Reviewed. -/
theorem anchor_NoGlobal_Corporate_p8wht : NoGlobal.Corporate.p8wht.rules.head?.map (·.rateBp) = some 2500 := by decide
