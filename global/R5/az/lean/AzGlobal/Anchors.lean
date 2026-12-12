import AzGlobal.Y2026.Families
import AzGlobal.Y2026.Pit

/-!
# AzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 417943), in force: Tax Code art. 101.1-1.1 (2026 private non-oil table 2: 3 % to 2 500 a month, 10 % to 8 000, 14 % above), e-qanun.az consolidated: "101.1-1.1. 2026-cı il yanvarın 1-dən 2027-ci il yanvarın 1-dək aşağıdakı cədvələ uyğun olaraq: 2-ci cədvəl | Vergi tutulan aylıq gəlirin məbləği | Verginin dərəcəsi | 2500 manatadək | 3 faiz | 2500 manatdan 8000 manatadək | 75 manat + 2500 manatdan 8000 manatadək olan məbləğin 10 faizi | 8000 manatdan çox olduqda | 625 manat + 8000 manatdan çox olan məbləğin 14 faizi". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Pit_table2 : AzGlobal.Y2026.Pit.table2 = TaxKernel.Schedule.ofList [(0, 300), (2500, 1000), (8000, 1400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 452633), in force: Tax Code of Azerbaijan (e-qanun.az consolidated HTML, Windows-1254, fetched 2026-12-11 via the laptop; the build server gets 403) art. 102.5: 50 manat a month: "102.5. Qohumluq dərəcəsindən asılı olmayaraq himayəsində azı üç nəfər, o cümlədən gündüz təhsil alan 23 yaşınadək şagirdlər və tələbələr olan ər və ya arvaddan birinin vergi tutulmalı olan aylıq gəliri 50 manat məbləğində azaldılır.". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Pit_dependantDeductionMonth : AzGlobal.Y2026.Pit.dependantDeductionMonth = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 416929), in force: Tax Code of Azerbaijan (e-qanun.az consolidated HTML, Windows-1254, fetched 2026-12-11 via the laptop; the build server gets 403) art. 101.1 table 1 (14 % to 2 500 a month, 350 + 25 %), art. 101.1-1.1 table 2 for 2026 (3 % to 2 500, 75 + 10 % to 8 000, 625 + 14 %), art. 102.1.6 (2 400 a year exempt when the annual wage is at most 30 000); boundary points 30 000 (private: 27 600 taxable = 2 300 a month x 3 %), 120 000 (private 625 + 14 % x 2 000 = 905 a month; public 350 + 25 % x 7 500 = 2 225 a month): "Maddə 101. Gəlir vergisinin dərəcəsi 101.1. Bu Məcəllənin 101.1-1-ci maddəsinin müddəaları nəzərə alınmaqla, fiziki şəxslərin muzdlu işdən aylıq gəlirlərindən vergi aşağıdakı cədvələ uyğun tutulur:[704] 1-ci cədvəl | Vergi tutulan aylıq gəlirin məbləği | Verginin məbləği | 2500 manatadək | 14 faiz | 2500 manatdan çox olduqda | 350 manat + 2500 manatdan çox olan məbləğin 25 faizi İki və ya daha çox". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Pit_annualWageTax26 : AzGlobal.Y2026.Pit.annualWageTax26 false 0 30000 = 12 * 69 ∧ AzGlobal.Y2026.Pit.annualWageTax26 false 0 120000 = 12 * 905 ∧ AzGlobal.Y2026.Pit.annualWageTax26 true 0 120000 = 12 * 2225 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 672683), in force: Tax Code of Azerbaijan art. 190.3.1, 190.3.5, 190.3.6, 190.3.8 (e-qanun consolidated, as amended by Law 297-VIIQD): spirits 5,0 / l, wine 0,2 / l, beer 0,4 / l, cigarettes 55,0 per 1 000: "190.3.1. içməli spirt (o cümlədən tərkibində 80 faizdən az spirt olmayan denaturlaşdırılmamış etil spirti; tərkibində 80 faizdən az spirt olan denaturlaşdırılmamış etil spirti) hər litrinə - 5,0 manat;[1225] 190.3.2. araq (vodka), tündləşdirilmiş içkilər və tündləşdirilmiş içki materialları, likyor və likyor məmulatları - hər litrinə 5,0 manat; [1226] 190.3.3. konyak və konyak materialları - hər l". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Consumption_aksiz26 : AzGlobal.Y2026.Consumption.aksiz26.rates.map (fun r => (r.perUnitNum, r.perUnitDen)) = [(50, 10), (2, 10), (4, 10), (550, 10000)] := by decide
