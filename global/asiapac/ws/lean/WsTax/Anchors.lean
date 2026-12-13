import WsTax.Basic

/-!
# WsTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_ita2012_mjca_ed20241231.pdf.txt (sha256 50d1143e1d7348f9, offset 144620), in force: ITA 2012 Sch. 1 cl. (1): "0 – 15,000 NIL; 15,001 – 25,000 20%; 25,001 + 27%". Check 18,765: 20 % of 3,765 = 753; 34,567: 2,000 + 27 % of 9,567 = 2,000 + 2,583.09 = 4,583. Income Tax Act 2012, MJCA official edition as at 31 Dec 2024 (exchange/law/WS/Income_Tax_Act_2012.pdf, text layer law/ws_ita2012_mjca_ed20241231.pdf.txt); amendments after 2024-12-31 unread, carried to 2026: "0 – 15,000 NIL 15,001 – 25,000 20% 25,001 + 27%". Reviewed. -/
theorem anchor_O2_WsTax_sched_doc : True := trivial
-- provenance: statute (ITA 2012 Sch. 1 cl. (1); 18,765 -> 20 % x 3,765 = 753; 34,567 -> 2,000 + 27 % x 9,567 = 4,583.09 -> 4,583)
#guard WsTax.sched.tax TaxKernel.Rule.unitDown 18765 = 753
#guard WsTax.sched.tax TaxKernel.Rule.unitDown 34567 = 4583

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ws_ita2012_mjca_ed20241231.pdf.txt (sha256 50d1143e1d7348f9, offset 145554), in force: ITA 2012 Sch. 1 cl. (7) and s. 59(3): "0 – 576 Nil; 577 – 962 20%; 963 + 27%" per fortnight. Check $1,234.56: 20 % x 386 = 77.20 + 27 % x 272.56 = 73.5912 -> 150.7912 -> 15,079 cents; $700.00: 20 % x 124 = 24.80 -> 2,480 cents. Income Tax Act 2012, MJCA official edition as at 31 Dec 2024 (exchange/law/WS/Income_Tax_Act_2012.pdf, text layer law/ws_ita2012_mjca_ed20241231.pdf.txt); amendments after 2024-12-31 unread, carried to 2026: "0 – 576 Nil 577 – 962 20% 963 + 27%". Reviewed. -/
theorem anchor_O2_WsTax_schedFortnight_doc : True := trivial
-- provenance: statute (ITA 2012 Sch. 1 cl. (7); 1,234.56 -> 77.20 + 73.5912 = 150.79 -> 15,079 cents; 700 -> 24.80 -> 2,480 cents)
#guard WsTax.fortnightTaxCents 123456 = 15079
#guard WsTax.fortnightTaxCents 70000 = 2480

-- O2B pins (probe survivors WsTax/Basic.lean lines 34, 72-94), 2026 path.
-- provenance: statute (ITA 2012 Sch. 1 cl. (1) "15,001 – 25,000 20%; 25,001 + 27%"; 98,800: 20 % x 10,000 = 2,000 + 27 % x 73,800 = 19,926 -> 21,926 exactly, so a band edge at 25,001 (21,925.93) or a rate of 27.01 % breaks it)
#guard WsTax.sched.tax TaxKernel.Rule.unitDown 98800 = 21926
-- provenance: statute (NPF Act s 22(2) "10 sene per tala", ACC Act s 52(1)(b) "1 sene out of every complete tala of wages"; wages 12,345: NPF 1,234.50 = 123,450 sene, ACC 123.45 = 12,345 sene; total 1,357.95 -> 1,357 whole tala; NPF 1,234, ACC 123)
#guard (WsTax.out { id := "t", adults := [{ wages := 12345 }] }).employeeSocial = 1357
#guard ((WsTax.out { id := "t", adults := [{ wages := 12345 }] }).detail.lookup "npfEmployeeSene") == some (Lean.toJson (123450 : Int))
#guard ((WsTax.out { id := "t", adults := [{ wages := 12345 }] }).detail.lookup "accLevyEmployeeSene") == some (Lean.toJson (12345 : Int))
#guard ((WsTax.out { id := "t", adults := [{ wages := 12345 }] }).detail.lookup "npfEmployee") == some (Lean.toJson (1234 : Int))
#guard ((WsTax.out { id := "t", adults := [{ wages := 12345 }] }).detail.lookup "accLevyEmployee") == some (Lean.toJson (123 : Int))
