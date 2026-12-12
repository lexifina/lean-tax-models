import IlGlobal.Y2026.PitLine

/-!
# IlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_btl_rates_employees_20261211.txt (sha256 14cdd76710dc7535, offset 3693), in force: National Insurance Institute (btl.gov.il) official rates for employees, ceiling of insurable income 51,910 a month from 01.01.2026 (NI Law s. 337 and Schedule 11, amounts updated under s. 2): "מחלק השכר שמעל מדרגת גביה מופחתת ועד ההכנסה המרבית החייבת בדמי ביטוח (שיעור מלא) - 51,910". Reviewed. -/
theorem anchor_IlGlobal_Y2026_ilCeil26 : IlGlobal.Y2026.ilCeil26 = 51910 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_btl_rates_employees_20261211.txt (sha256 14cdd76710dc7535, offset 3609), in force: National Insurance Institute (btl.gov.il) official rates for employees: reduced band to 7,703 a month from 01.01.2026, employer 4.51 % (from 01.01.2025) and 7.6 % above it (NI Law s. 337, Schedules 10 and 11, temporary order 2025-2026); points 80,000 a year (4.51 % = 3,608) and 10,000 above 12 x 7,703 (7.6 % = 760): "מחלק השכר שעד מדרגת גביה מופחתת (שיעור מופחת) - 7,703 ש"ח (החל ב- 01.01.2026) ​ ​ | מחלק השכר שמעל מדרגת גביה מופחתת ועד ההכנסה המרבית החייבת בדמי ביטוח (שיעור מלא) - 51,910 ש"ח (החל ב- 01.01.2026) ​ ​ | ​ | מעסיק | עובד | סך הכול | מעסיק | עובד | סך הכול | דמי ביטוח לאומי | 4.51% (החל ב- 01.01.2025) | 1.04% (החל ב- 01.01.2025) | 5.55% (החל ב- 01.01.2025) | 7.6% (החל ב- 01.01.2019)". Reviewed. -/
theorem anchor_IlGlobal_Y2026_social26 : (IlGlobal.Y2026.social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 80000 }] } } []).map (·.due) = [3608] ∧ ((IlGlobal.Y2026.social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 102436 }] } } []).map (·.due)).drop 1 = [760] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/il_btl_health_pensioners_20261211.txt (sha256 d982a982307a1778, offset 4788), in force: National Insurance Institute (btl.gov.il) official health-insurance rates for pension recipients from 01.01.2026 (NHI Law s. 14 (e)): 123 with income supplement, 237 single, 340 for a couple; three points (12 months each): "בתוספת השלמת הכנסה - ישלם סכום מינימלי של 123 ש"ח (החל ב- 01.01.2026) מקבל קצבת אזרח ותיק ליחיד ללא השלמת הכנסה - ישלם 237 ש"ח (החל ב- 01.01.2026). גבר שמקבל קצבת אזרח ותיק עם תוספת בעבור אשתו, או שני בני זוג שמקבלים קצבאות זקנה מכוח עצמם - ינוכו מקצבתו של הגבר דמי ביטוח בריאות בשיעור של 340 ש"ח (החל ב- 01.01.2026)". Reviewed. -/
theorem anchor_IlGlobal_Y2026_nhiPensioner26 : (IlGlobal.Y2026.nhiPensioner26.run [] { id := "t", year := 2026, household := { id := "t", raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)]])] } } []).map (·.due) = [12 * 237] ∧ (IlGlobal.Y2026.nhiPensioner26.run [] { id := "t", year := 2026, household := { id := "t", raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true), ("ilIncomeSupplement", Lean.Json.bool true)]])] } } []).map (·.due) = [12 * 123] ∧ (IlGlobal.Y2026.nhiPensioner26.run [] { id := "t", year := 2026, household := { id := "t", married := true, raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)], Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)]])] } } []).map (·.due) = [12 * 340] := by decide
