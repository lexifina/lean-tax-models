import InGlobal.Y2026.Consumption

/-!
# InGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_266209_gsr641E_2025-09-17.txt (sha256 8c3067b510dcc1d5, offset 176265), in force: Notification No. 9/2025-Central Tax (Rate), G.S.R. 641(E), 17.9.2025 (e-gazette 266209, in force 22.9.2025; superseding 01/2017): central tax 2.5 / 9 / 20 % for Schedules I / II / III; with the equal state tax (SGST / UTGST) the GST slots are 5 / 18 / 40 % (the 28 % slot and the threshold are not anchored): "hereby notifies the rate of central tax of- (i) 2.5 per cent. in respect of goods specified in Schedule I; (ii) 9 per cent. in respect of goods specified in Schedule II; (iii) 20 per cent. in respect of goods specified in Schedule III;". Reviewed. -/
theorem anchor_InGlobal_Y2026_Consumption_gst3 : InGlobal.Y2026.Consumption.gst3.reduced = 2 * 25 * 10 ∧ InGlobal.Y2026.Consumption.gst3.standard = 2 * 9 * 100 ∧ InGlobal.Y2026.Consumption.gst3.reduced2 = 2 * 20 * 100 := by decide
