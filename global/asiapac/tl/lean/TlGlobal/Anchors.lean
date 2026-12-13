import TlGlobal.Consumption
import TlGlobal.Y2026.Pit

/-!
# TlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl23_2026_art2_gl_20260813.txt (sha256 62e32ad911c8d51c, offset 456), in force: DL 18/2012 art. 10.º n.º 1 as worded by Decreto-Lei n.º 23/2026 art. 2.º (Jornal da República Série I N.º 32 of 12.8.2026, in force 13.8.2026; lexifina/timor-leste-law@e5d4600 copy): US$ 7 pre-school, 8 basic 1st-2nd cycle, 9 basic 3rd cycle, 10 secondary; points at ages 4 / 8 / 13 / 16 (model age mapping per Lei 4/2026): "a) US$ 7 para cada criança que frequente a educação préescolar; b) US$ 8 para cada criança que frequente o 1.º ou o 2.º ciclo do ensino básico; c) US$ 9 para cada criança que frequente o 3.º ciclo do ensino básico; d) US$ 10 para cada criança que frequente o ensino secundário geral ou ensino técnico-vocacional.". Reviewed. -/
theorem anchor_TlGlobal_Y2026_childMonthlyBolsa2026 : TlGlobal.Y2026.childMonthlyBolsa2026 4 false = 7 ∧ TlGlobal.Y2026.childMonthlyBolsa2026 8 false = 8 ∧ TlGlobal.Y2026.childMonthlyBolsa2026 13 false = 9 ∧ TlGlobal.Y2026.childMonthlyBolsa2026 16 false = 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei8_2008_rep2019_anexos_p84-86.txt (sha256 d92a5284271fc572, offset 3317), in force: Lei 8/2008 Anexo I b) as republished by Lei 5/2019; in force 2026: "igual ou superior a US$ 500: 5%". Reviewed.B. -/
theorem anchor_TlGlobal_Consumption_servicesTax : TlGlobal.Consumption.servicesRateBp = 5 * 100 ∧ (TlGlobal.Consumption.servicesTax [{ good := .hotels, amount := 10000 }]).map (·.due) = [10000 * 5 / 100] := by decide
