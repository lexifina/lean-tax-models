import LiGlobal.Consumption
import LiGlobal.Corporate
import LiGlobal.Social
import LiGlobal.X1Vehicles5

/-!
# LiGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/steg_konso.txt (sha256 1995ccadf99323be, offset 92327), in force: Steuergesetz (SteG, LGBl. 2010 Nr. 340, LR 640.0), Lilex consolidated version "Fassung: 01.07.2026" (gesetze.li/konso/pdf/2010340000, saved 21.11.2026), in force for 2026; same figures as the 2025 version the model cites: Art. 61, Art. 62 Abs. 2: "Art. 61 Steuersatz Die Ertragssteuer beträgt 12,5 % des steuerpflichtigen Reinertrags. Art. 62 Mindestertragssteuer 1) Unbeschränkt oder beschränkt steuerpflichtige juristische Personen, bei denen die Steuer nicht mittels Steuerabzug an der Quelle abgegolten wird (Art. 63a Abs. 3), unterliegen einer Mindestertragssteuer, welche unab- hängig von der Dauer der Steuerpflicht im jeweiligen Steuerjahr ". Reviewed. -/
theorem anchor_LiGlobal_Corporate_cit : LiGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (125 * 100 / 10) ∧ LiGlobal.Corporate.cit.minFixed = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mwstg_fassung20260101.txt (sha256 60faa90d915232e0, offset 48185), in force: Mehrwertsteuergesetz (MWSTG, LGBl. 2009 Nr. 330, LR 641.20), Lilex "Fassung: 01.01.2026" (fetched 12.12.2026): Art. 25 Abs. 1-2: "Art. 25 Steuersätze 1) Die Steuer beträgt 8,1 % (Normalsatz); vorbehalten bleiben Abs. 2 und 4.66 2) Der reduzierte Steuersatz von 2,6 %". Reviewed. -/
theorem anchor_LiGlobal_Consumption_vat : LiGlobal.Consumption.vat.standard = 81 * 100 / 10 ∧ LiGlobal.Consumption.vat.reduced = 26 * 100 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mwstg_fassung20260101.txt (sha256 60faa90d915232e0, offset 50749), in force: Mehrwertsteuergesetz (MWSTG, LGBl. 2009 Nr. 330, LR 641.20), Lilex "Fassung: 01.01.2026" (fetched 12.12.2026): Art. 25 Abs. 4: "4) Die Steuer auf Beherbergungsleistungen beträgt 3,8 % (Sondersatz).". Reviewed. -/
theorem anchor_LiGlobal_Consumption_vat_hotel : LiGlobal.Consumption.vat.reduced2 = 38 * 100 / 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mwstg_fassung20260101.txt (sha256 60faa90d915232e0, offset 11284), in force: Mehrwertsteuergesetz (MWSTG, LGBl. 2009 Nr. 330, LR 641.20), Lilex "Fassung: 01.01.2026" (fetched 12.12.2026): Art. 10 Abs. 2 Bst. a: "2) Von der Steuerpflicht ist befreit, wer:15 a) innerhalb eines Jahres im In- und Ausland weniger als 100 000 Franken Umsatz". Reviewed. -/
theorem anchor_LiGlobal_Consumption_vat_threshold : LiGlobal.Consumption.vat.threshold = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/li_ahvg_lr831_10_konso2026.md (sha256 944f0a618aad53e6, offset 19911), in force: in force 2026: AHVG LR 831.10 consolidated version effective 2026-01-01 (gesetze.li konso 1952029000 via liechtenstein-law mirror), Art. 41 Abs. 1: 8.25 %; IVG LR 831.20 Art. 27 Abs. 4 "1.35 % des massgebenden Einkommens" (law/li_ivg_lr831_20_art027.md); FZEG LR 836.0 Art. 46 Bst. a "2.1 % auf das ... beitragspflichtige Einkommen" (law/li_fzeg_lr836_0_konso2026.md, version 1.1.2026). Checks: 825+135+210 = 1170 bp for 2026; minimum 3000 x 11.70 % x 1.05 (AHVV Art. 66 5 % Verwaltungskosten) = 368.55 -> 369. Not checked here: 2025 FAK 1.9 %: "1) Vom Einkommen aus selbständiger Erwerbstätigkeit wird ein Beitrag von 8.25 % erhoben, wobei das Einkommen auf die nächsten 100 Franken abgerundet wird.". Reviewed. -/
theorem anchor_O2_LiGlobal_Social_seRateBp_doc : True := trivial
-- provenance: statute (AHVG Art. 41 Abs. 1 8.25 %, IVG Art. 27 Abs. 4 1.35 %, FZEG Art. 46 Bst. a 2.1 %; 3000*1170/10000*1.05 = 368.55)
#guard LiGlobal.Social.seRateBp 2026 == 1170 && LiGlobal.Social.seMinDue 2026 == 369

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/li_mfstg_lr641_51_art012.md (sha256 6cd705a1b0142684, offset 200), in force: in force 2026: Motorfahrzeugsteuergesetz LR 641.51, only consolidated version effective 2019-10-01 (gesetze.li konso 1994078000 via mirror), Art. 12 Abs. 1-3 (114.10; cars 29.65/34.25, vans 18.25/6.85, trucks 9.15/6.85 per 100 kg) and Art. 7 Abs. 2 (whole francs, law/li_mfstg_lr641_51_art007.md). Checks (mass rounded up to 100 kg): car 1450->1500: 114.10+5*29.65=262.35->262; car 2550->2600: 114.10+10*29.65+6*34.25=616.10->616; van 2550->2600: 114.10+10*18.25+6*6.85=337.70->338; truck 3501->3600: 114.10+26*9.15=352.00; truck 15250->15300: 114.10+110*9.15+33*6.85=1346.65->1347. Not checked here: exemptions Art. 4, motorcycles, trailers: "- c) ab 2 001 kg Gesamtgewicht: 34.25 Franken pro 100 kg.". Reviewed. -/
theorem anchor_O2_LiGlobal_X1Vehicles5_taxes26_doc : True := trivial
-- provenance: statute (Motorfahrzeugsteuergesetz LR 641.51 Art. 12 Abs. 1-3, Art. 7 Abs. 2; arithmetic in in_force)
#guard LiGlobal.X1Vehicles5.dues LiGlobal.X1Vehicles5.family26 (LiGlobal.X1Vehicles5.gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1450,\"fuel\":\"petrol\"}]}") == [262] && LiGlobal.X1Vehicles5.dues LiGlobal.X1Vehicles5.family26 (LiGlobal.X1Vehicles5.gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":2550,\"fuel\":\"petrol\"}]}") == [616] && LiGlobal.X1Vehicles5.dues LiGlobal.X1Vehicles5.family26 (LiGlobal.X1Vehicles5.gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"van\",\"massKg\":2550,\"fuel\":\"petrol\"}]}") == [338] && LiGlobal.X1Vehicles5.dues LiGlobal.X1Vehicles5.family26 (LiGlobal.X1Vehicles5.gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"truck\",\"massKg\":3501,\"fuel\":\"petrol\"}]}") == [352] && LiGlobal.X1Vehicles5.dues LiGlobal.X1Vehicles5.family26 (LiGlobal.X1Vehicles5.gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"truck\",\"massKg\":15250,\"fuel\":\"petrol\"}]}") == [1347]
