import AzGlobal.Consumption
import AzGlobal.Corporate
import AzGlobal.Property
import AzGlobal.Social
import AzGlobal.Transfers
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 639126), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 173.1 VAT 18 %: "173.1. ƏDV-nin dərəcəsi hər vergi tutulan əməliyyat�n və hər vergi tutulan idxal�n dəyərinin 18 faizidir.". Reviewed. -/
theorem anchor_AzGlobal_vatStd_a21 : AzGlobal.vatStd = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 569108), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 155.1 VAT registration above 200.000 manat in a 12-month period: "155.1. Sahibkarl�q fəaliyyəti g�stərən və ard�c�l 12 ayl�q d�vr�n istənilən ay�nda (aylar�nda) vergi tutulan əməliyyatlar�n�n həcmi 200.000 manatdan". Reviewed. -/
theorem anchor_AzGlobal_vatThreshold_a21 : AzGlobal.vatThreshold = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 506931), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 122.1 dividends 5 %: "122.1. Rezident m�əssisə tərəfindən �dənilən dividenddən �dəmə mənbəyində 5 faiz". Reviewed. -/
theorem anchor_AzGlobal_azWht_div_a21 : (AzGlobal.azWht.rules.filter (·.kind == .dividend)).map (·.rateBp) = [5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 508707), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 123.1 interest 10 %: "123.1. Rezident fiziki �əxsə, qeyri-rezident fiziki �əxsin Azərbaycan Respublikas�ndak� daimi n�mayəndəliyinə (maliyyə lizinqini həyata ke�irən fiziki �əxslər istisna olmaqla) və Azərbaycan Respublikas�nda daimi n�mayəndəliyi olmayan qeyri-rezidentə rezident tərəfindən və ya qeyri-rezidentin daimi n�mayəndəliyi tərəfindən, yaxud bu c�r n�mayəndəliyin ad�ndan �dənilən faizlərdən, o c�mlədən maliyyə". Reviewed. -/
theorem anchor_AzGlobal_azWht_int_a21 : (AzGlobal.azWht.rules.filter (·.kind == .interest)).map (·.rateBp) = [10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 510283), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 124.1 rents and royalties 14 %: "124.1. Da��nan və da��nmaz əmlak ���n icarə haqq�ndan, həm�inin rezidentin və ya qeyri-rezidentin Azərbaycan Respublikas�ndak� daimi n�mayəndəliyinin �dədiyi və ya onun ad�ndan �dənilən royaltidən gəlir bu Məcəllənin 13.2.16-c� maddəsinə uy�un olaraq Azərbaycan mənbəyindən əldə edilmi�dirsə, �dəmə mənbəyində 14 faiz". Reviewed. -/
theorem anchor_AzGlobal_azWht_roy_a21 : (AzGlobal.azWht.rules.filter (fun r => r.kind == .royalty || r.kind == .rent)).map (·.rateBp) = [14 * 100, 14 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211.txt (sha256 034546fa9421a883, offset 513214), in force: Vergi Məcəlləsi (Tax Code of Azerbaijan), e-qanun.az consolidated text fetched 2026-12-11 (law/vm46948_eqanun_20261211.txt, saved by A8, not compared for these): art. 125.1.5 works and services of non-residents 10 %: "125.1.5. bu Məcəllənin 125.1.1-ci � 125.1.4-c�, 125.1.6-c� � 125.1.8-ci və 125.1-1-ci maddələrində g�stərilən gəlirlər istisna olmaqla, h�quqi �əxslərin və vergi �dəyicisi kimi u�ota al�nm�� fiziki �əxslərin i�lərin g�r�lməsindən və ya xidmətlərin g�stərilməsindən əldə edilən gəlirlər və Azərbaycan mənbəyindən əldə edilən digər gəlirlər �zrə �dəmələri � 10 faiz;". Reviewed. -/
theorem anchor_AzGlobal_azWht_svc_a21 : (AzGlobal.azWht.rules.filter (·.kind == .services)).map (·.rateBp) = [10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 639103), in force: Tax Code of Azerbaijan (e-qanun.az consolidated, fetched 2026-12-11) art. 173.1: VAT 18 %; in force 2026: "173.1. ƏDV-nin dərəcəsi hər vergi tutulan əməliyyatın və hər vergi tutulan idxalın dəyərinin 18 faizidir.". Reviewed. -/
theorem anchor_AzGlobal_vatStd_o3 : AzGlobal.vatStd = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 569188), in force: Tax Code of Azerbaijan (e-qanun.az consolidated, fetched 2026-12-11) art. 155.1: registration above 200 000 manat; in force 2026: "vergi tutulan əməliyyatlarının həcmi 200.000 manatdan artıq olan şəxslər". Reviewed. -/
theorem anchor_AzGlobal_vatThreshold_o3 : AzGlobal.vatThreshold = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 506918), in force: Tax Code of Azerbaijan (e-qanun.az consolidated, fetched 2026-12-11) art. 122.1 dividends 5 %, 123.1 interest 10 % ("ödəniş mənbəyində 10 faiz dərəcə ilə vergi tutulur"), 124.1 rent/royalty 14 % ("ödəmə mənbəyində 14 faiz dərəcə ilə vergi tutulur"), 125.1.5 other 10 % ("mənbəyindən əldə edilən digər gəlirlər üzrə ödəmələri – 10 faiz"); in force 2026: "122.1. Rezident müəssisə tərəfindən ödənilən dividenddən ödəmə mənbəyində 5 faiz dərəcə ilə vergi tutulur.". Reviewed. -/
theorem anchor_AzGlobal_azWht_o3 : AzGlobal.azWht.rules.map (·.rateBp) = [500, 1000, 1400, 1400, 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 693003), in force: Tax Code of Azerbaijan (e-qanun.az consolidated, fetched 2026-12-11) art. 198.1.1: 0,4 / 0,3 / 0,2 / 0,1 manat per m2 of dwelling above 30 m2 ("onların 30 kvadratmetrdən artıq olan hissəsinin"); in force 2026: "| Bakı | 0,4 | Gəncə, Sumqayıt şəhərləri və Abşeron rayonu | 0,3 | Digər şəhərlər (rayon tabeliyində olan şəhərlər istisna olmaqla), rayon mərkəzləri | 0,2 |". Reviewed. -/
theorem anchor_AzGlobal_bldRate_o3 : (List.map AzGlobal.bldRate [1, 2, 3, 4]) = [40, 30, 20, 10] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vm46948_eqanun_20261211_cp1254.txt (sha256 cdd54fe1c5f79f1a, offset 713767), in force: Tax Code of Azerbaijan (e-qanun.az consolidated, fetched 2026-12-11) art. 206.3 housing land columns: 0,6/1,2, 0,5/1,0, 0,3/0,6, 0,1/0,2 manat per 100 m2 (to / above 10 000 m2); in force 2026: "| Bakı şəhəri, habelə onun qəsəbə və kəndləri | 10 | 20 | 0,6 | 1,2 | Gəncə, Sumqayıt, Xırdalan şəhərləri və Abşeron rayonunun qəsəbə və kəndləri | 8 | 16 | 0,5 | 1,0 | Digər şəhərlər və rayon mərkəzləri | 4 | 8 | 0,3 | 0,6 | Rayon tabeliyində olan şəhərlər, qəsəbələr və kəndlər | 2 | 4 | 0,1 | 0,2". Reviewed. -/
theorem anchor_AzGlobal_landRates_o3 : (List.map AzGlobal.landRates [1, 2, 3, 4]) = [(60, 120), (50, 100), (30, 60), (10, 20)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_223-IIQ_m10_20261213.md (sha256 b8a60f3f7eb75b8d, offset 851), in force: Law 223-IIQ on state duty art. 10.1.2 (azerbaijan-law mirror, current main): 280 manat; in force 2026: "müqavilə üzrə əmlak başqa şəxslərin mülkiyyətinə keçirsə". Reviewed. -/
theorem anchor_AzGlobal_notarialDuty_o3 : AzGlobal.notarialDuty = 280 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_725-IQ_m15-10_20261213.md (sha256 cdef497e5c8c0123, offset 802), in force: Law 725-IQ art. 15-10.1.2 (state and oil-gas employer): 2 % to 8 000 manat a month (96 000 a year), 0,5 % above; 2%*96000=1920, +0,5%*24000=120 -> 2040; in force 2026: "sığortalı tərəfindən işçinin əməkhaqqının 8000 manatadək olan hissəsindən 2 faiz, 8000 manatdan yuxarı olan hissəsindən 0,5 faiz". Reviewed. -/
theorem anchor_AzGlobal_medEmployer_o3 : AzGlobal.medEmployer 96000 = 1920 ∧ AzGlobal.medEmployer 120000 = 2040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_250-IQ_m14_20261213.md (sha256 f7f3dffa453087df, offset 1199), in force: Law 250-IQ art. 14.4 as restated by 297-VIIQD (from 1.1.2026): employer 22 % to 200 manat a month, 44 + 15 % to 8 000 ("44 manat + 200 manatdan 8000 manatadək olan hissənin 15 faizi"), 1214 + 11 % above ("1214 manat + 8000 manatdan çox olan hissənin 11 faizi"); 14.3.1 flat 22 %. Annual: 22%*2400=528; 528+15%*93600=14568; 14568+11%*24000=17208; flat 22%*120000=26400: "200 manatadək | 25 faiz | 3 faiz | 22 faiz". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Social_ssiEmployer26_o3 : AzGlobal.Y2026.Social.ssiEmployer26 false 2400 = 528 ∧ AzGlobal.Y2026.Social.ssiEmployer26 false 96000 = 14568 ∧ AzGlobal.Y2026.Social.ssiEmployer26 false 120000 = 17208 ∧ AzGlobal.Y2026.Social.ssiEmployer26 true 120000 = 26400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_725-IQ_m15-10_20261213.md (sha256 cdef497e5c8c0123, offset 1191), in force: Law 725-IQ art. 15-10.1.2-1 (297-VIIQD, from 1.1.2026) non-oil private employer: 2 % to 2 500 manat a month (30 000 a year), 0,5 % above; 2%*30000=600, +0,5%*90000=450 -> 1050: "sığortalı tərəfindən işçinin əməkhaqqının 2500 manatadək olan hissəsindən 2 faiz, 2500 manatdan yuxarı olan hissəsindən 0,5 faiz". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Social_medEmployer26_o3 : AzGlobal.Y2026.Social.medEmployer26 false 30000 = 600 ∧ AzGlobal.Y2026.Social.medEmployer26 false 120000 = 1050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_725-IQ_m15-10_20261213.md (sha256 cdef497e5c8c0123, offset 1321), in force: Law 725-IQ art. 15-10.1.2-1 (297-VIIQD, from 1.1.2026) employee: 2 % to 2 500 manat a month, 0,5 % above: "sığortaolunan tərəfindən əməkhaqqının 2500 manatadək olan hissəsindən 2 faiz, 2500 manatdan yuxarı olan hissəsindən 0,5 faiz". Reviewed. -/
theorem anchor_AzGlobal_Y2026_Pit_medical26_o3 : AzGlobal.Y2026.Pit.medical26 = TaxKernel.Schedule.ofList [(0, 200), (2500, 50)] := rfl
