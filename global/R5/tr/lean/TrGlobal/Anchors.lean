import TrGlobal.Consumption
import TrGlobal.Corporate
import TrGlobal.Payroll
import TrGlobal.Vehicles
import TrGlobal.Y2026.Consumption
import TrGlobal.Y2026.FuelNotices
import TrGlobal.Y2026.Payroll
import TrGlobal.Y2026.Pit
import TrGlobal.Y2026.Social
import TrGlobal.Y2026.Vehicles
import TrGlobal.Y2026.Wealth

/-!
# TrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-30_gvgt332_ocr.txt (sha256 70a6b1f1396249f2, offset 6088), in force: 2026: "1.000.000 TL'nin 400.000 TL'si icin 70.500 TL, (iicret gelirlerinde 1.500.000 TL'nin 400.000 TL'si icin 70.500 TL), fazlasi % 27". Reviewed. -/
-- provenance: statute (GVK 193 art. 21(2): «103 üncü maddede yazılı tarifenin üçüncü diliminde ücret gelirleri için yer alan tutarı aşanlar bu istisnadan faydalanmazlar»; GVGT Seri 332 (RG 31.12.2025) art. (3), 2026 tariff, third bracket for wage income «1.500.000 TL'nin 400.000 TL'si için 70.500 TL» -> 1 500 000 TL)
theorem anchor_tr_rentExemptLimitTL26 : TrGlobal.Y2026.Pit.rentExemptLimitTL26 = 1500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-30_gvgt332_ocr.txt (sha256 70a6b1f1396249f2, offset 6217), in force: 2026: "5.300.000 TL'nin 1.000.000 TL'si icin 232.500 TL". Reviewed. -/
-- provenance: statute (GVK 193 art. 86(1)(b): wages from one employer taxed by withholding «103 üncü maddede yazılı tarifenin dördüncü gelir diliminde yer alan tutarı aşmayan ücretler» need no return; GVGT Seri 332 (RG 31.12.2025) art. (3), 2026 tariff, fourth bracket upper limit «5.300.000 TL» -> 5 300 000 TL; the multi-employer second-bracket test of 86(1)(b) is not modelled here)
theorem anchor_tr_wageDeclLimitTL26 : TrGlobal.Y2026.Pit.wageDeclLimitTL26 = 5300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-30_gvgt332_ocr.txt (sha256 70a6b1f1396249f2, offset 6005), in force: Gelir Vergisi Genel Tebliği (Seri No: 332), Resmî Gazete 31.12.2025 (5. Mükerrer) No. 33124, md. 2 (3): GVK md. 103 tariff for 2026 income (OCR of the official PDF, eng model; digits checked against the model); rates join the next amount in the number scanner: text_values are the amounts: "190.000 TL'ye kadar % 15 400.000 TL'nin 190.000 TL'si igin 28.500 TL, fazlasi % 20 1.000.000 TL'nin 400.000 TL'si icin 70.500 TL, (iicret gelirlerinde 1.500.000 TL'nin 400.000 TL'si icin 70.500 TL), fazlasi % 27 5.300.000 TL'nin 1.000.000 TL'si icin 232.500 TL, (iicret gelirlerinde 5.300.000 TL'nin 1.500.000 TL'si icin 367.500 TL), fazlasi % 35 5.300.000 TL'den fazlasinin 5.300.000 TL'si igin 1.73". Reviewed. -/
theorem anchor_TrGlobal_Y2026_Pit_tariffs26 : TrGlobal.Y2026.Pit.tariffTL26 = TaxKernel.Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1000000, 3500), (5300000, 4000)] ∧ TrGlobal.Y2026.Pit.wageTariffTL26 = TaxKernel.Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1500000, 3500), (5300000, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-30_gvgt332_ocr.txt (sha256 70a6b1f1396249f2, offset 3083), in force: Gelir Vergisi Genel Tebliği (Seri No: 332), Resmî Gazete 31.12.2025 (5. Mükerrer) No. 33124, md. 2 (2) b): GVK md. 21 exemption for 2026 income (OCR of the official PDF, eng model; digits checked against the model) (OCR "tutar1" joins the amount in the number scanner: no text_values): "21 inci maddesinin birinci fikrasinda yer alan mesken kira gelirleri igin uygulanan istisna tutar1 58.000 TL". Reviewed. -/
theorem anchor_TrGlobal_Y2026_Pit_rentExemptTL26 : TrGlobal.Y2026.Pit.rentExemptTL26 = 58000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_otv3_03012025_3sayili.txt (sha256 c87784bb7d9efb6e, offset 3696), in force: 3.1.2025 to 2.7.2025 (GİB (III) sayılı liste, ÖTV Kanunu 4760 art. 12(3) update, Yürürlük 3/1/2025); 2025 key: "2402.20 Tütün içeren sigaralar 53,5 1,8313 8,3896". Reviewed.B. -/
-- provenance: statute (GİB (III) sayılı liste (Yürürlük: 3/1/2025), (B) cetveli «2402.20 Tütün içeren sigaralar 53,5 1,8313 8,3896»: maktu vergi 8,3896 TL per package -> 83896 (unit 1/10000 TL))
theorem anchor_tr_maktu25a : TrGlobal.maktu25a = 83896 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_otv3_03072025_3sayili.txt (sha256 92ea562897a30a65, offset 3697), in force: from 3.7.2025 (GİB (III) sayılı liste, Yürürlük 3/7/2025); 2025 key: "2402.20 Tütün içeren sigaralar 50 2,1189 12,1495". Reviewed.B. -/
-- provenance: statute (GİB (III) sayılı liste (Yürürlük: 3/7/2025), (B) cetveli «2402.20 Tütün içeren sigaralar 50 2,1189 12,1495»: asgari maktu vergi 2,1189 TL per cigarette -> 21189 (unit 1/10000 TL))
theorem anchor_tr_asgari25b : TrGlobal.asgari25b = 21189 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_otv3_03072025_3sayili.txt (sha256 92ea562897a30a65, offset 3697), in force: from 3.7.2025 (GİB (III) sayılı liste, Yürürlük 3/7/2025); 2025 key: "2402.20 Tütün içeren sigaralar 50 2,1189 12,1495". Reviewed.B. -/
-- provenance: statute (GİB (III) sayılı liste (Yürürlük: 3/7/2025), (B) cetveli «2402.20 Tütün içeren sigaralar 50 2,1189 12,1495»: maktu vergi 12,1495 TL per package -> 121495 (unit 1/10000 TL))
theorem anchor_tr_maktu25b : TrGlobal.maktu25b = 121495 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_rg_20241230M2-10-1_harc_seri96_ek_ocr_p6.txt (sha256 e5155dfd6e52005a, offset 2022), in force: 2025 key (Harçlar Kanunu Genel Tebliği Seri 96, RG 30.12.2024, 492 tariff (8) IV-1 work permit, 1.1.2025 to 31.12.2025): "1 ya kadar (1 yit dahil) (Stire uzatumlari da her yil igin ay miktarda harca tabidir.} 10,571,60". Reviewed.B. -/
-- provenance: statute (Harçlar Genel Tebliği Seri 96 (RG 30.12.2024) ek, 492 tariff IV-1 çalışma izni «1 yıla kadar (1 yıl dahil) (Süre uzatımları da her yıl için aynı miktarda harca tabidir.) 10.571,60» TL (OCR prints «10,571,60») -> 1 057 160 kuruş)
theorem anchor_tr_permitKurus : TrGlobal.permitKurus = 1057160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-28_harc98_ocr_p6.txt (sha256 7a6610e9af06fe1b, offset 4979), in force: 2026 (Harçlar Kanunu Genel Tebliği Seri 98, RG 31.12.2025 5. mük., 492 tariff (8) IV work permit, in force 1.1.2026): "1 yila kadar (1 yil dahil) (Stire uzatimlart da her yil icin ayn miktarda harca tabidir.) 12.574,90". Reviewed.B. -/
-- provenance: statute (Harçlar Kanunu Genel Tebliği Seri 98, RG 31.12.2025 (5. mük.), 492 sayılı Kanun (8) sayılı tarife IV, çalışma izni «1 yıla kadar (1 yıl dahil) (Süre uzatımları da her yıl için aynı miktarda harca tabidir.) 12.574,90» TL -> 1 257 490 kuruş; OCR of the official PDF, 600 dpi)
theorem anchor_tr_permitKurus26 : TrGlobal.Y2026.permitKurus26 = 1257490 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/csgb_asgari2026.txt (sha256 1735d1c1687ce22d, offset 197), in force: 2026: "01.01.2026 - 31.12.2026 26005,5 NET ASGARİ ÜCRETİN İŞVERENE MALİYETİ (TL/AY) HESABI (TL/AY) BRÜT ASGARİ ÜCRET 33.030,00". Reviewed.B. -/
-- provenance: official-example (ÇSGB, «Asgari ücretin net hesabı ve işverene maliyeti» 01.01.2026 - 31.12.2026: «BRÜT ASGARİ ÜCRET 33.030,00» -> 33 030,00 TL = 3 303 000 kuruş; ministry publication of the Asgari Ücret Tespit Komisyonu decision, the RG decision text itself is not saved)
theorem anchor_tr_minWage26 : TrGlobal.Y2026.Pit.minWage26 = 33030 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_khk633_ekmadde4.md (sha256 ae232bb887938e39, offset 228), in force: KHK 633 ek madde 4(1) as amended by Law 7546 art. 14 (27.3.2025), for births from 1.1.2025, in force 2026; the article lets the President raise the amounts up to the VUK revaluation rate: no 2026 increase decision found in tr/law or the mirror (to confirm): "a) Birinci çocuk için tek seferlik 5.000 TL,". Reviewed.B. -/
-- provenance: statute (KHK 633 ek madde 4(1) (Değişik: 27/3/2025-7546/14 md.): «a) Birinci çocuk için tek seferlik 5.000 TL» -> 5000)
theorem anchor_tr_dogumYardimiFirstOneTimeTL26 : TrGlobal.Y2026.Pit.dogumYardimiFirstOneTimeTL26 = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_khk633_ekmadde4.md (sha256 ae232bb887938e39, offset 356), in force: KHK 633 ek madde 4(1) as amended by Law 7546 art. 14 (27.3.2025), for births from 1.1.2025, in force 2026; the article lets the President raise the amounts up to the VUK revaluation rate: no 2026 increase decision found in tr/law or the mirror (to confirm): "(altmışıncı ay dâhil) aylık 1.500 TL,". Reviewed.B. -/
-- provenance: statute (KHK 633 ek madde 4(1) (Değişik: 27/3/2025-7546/14 md.): «b) İkinci çocuk için ... aylık 1.500 TL» -> 1500 per month)
theorem anchor_tr_dogumYardimiSecondMonthlyTL26 : TrGlobal.Y2026.Pit.dogumYardimiSecondMonthlyTL26 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_khk633_ekmadde4.md (sha256 ae232bb887938e39, offset 491), in force: KHK 633 ek madde 4(1) as amended by Law 7546 art. 14 (27.3.2025), for births from 1.1.2025, in force 2026; the article lets the President raise the amounts up to the VUK revaluation rate: no 2026 increase decision found in tr/law or the mirror (to confirm): "(altmışıncı ay dâhil) aylık 5.000 TL,". Reviewed.B. -/
-- provenance: statute (KHK 633 ek madde 4(1) (Değişik: 27/3/2025-7546/14 md.): «c) Üçüncü ve sonraki çocuklar için ... aylık 5.000 TL» -> 5000 per month)
theorem anchor_tr_dogumYardimiThirdPlusMonthlyTL26 : TrGlobal.Y2026.Pit.dogumYardimiThirdPlusMonthlyTL26 = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-26_emlak88_ocr.txt (sha256 8a1c454eb7b72eae, offset 1639), in force: 2026 (Emlak Vergisi Kanunu Genel Tebliği Seri 88, RG 31.12.2025, art. 3: Law 1319 art. 42 değerli konut threshold for 2026): "oraninda artirilmasi suretiyle 17.711.000 Tiirk lirasi olarak tespit edilmistir.". Reviewed.B. -/
-- provenance: statute (Emlak Vergisi Kanunu Genel Tebliği Seri 88 (RG 31.12.2025) md. 3: değerli konut threshold «17.711.000 Türk lirası olarak tespit edilmiştir» -> 17 711 000 TL)
theorem anchor_tr_dkThreshold26 : TrGlobal.Y2026.dkThreshold26 = 17711000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-30_gvgt332_ocr.txt (sha256 70a6b1f1396249f2, offset 6005), in force: Gelir Vergisi Genel Tebliği Seri No 332 (RG 31.12.2025 M5), GVK art. 103 tariff for 2026 income, wage-income column (OCR of the RG PDF); same text as A1's tariffTL26 anchor: "190.000 TL'ye kadar % 15 400.000 TL'nin 190.000 TL'si igin 28.500 TL, fazlasi % 20 1.000.000 TL'nin 400.000 TL'si icin 70.500 TL, (iicret gelirlerinde 1.500.000 TL'nin 400.000 TL'si icin 70.500 TL), fazlasi % 27 5.300.000 TL'nin 1.000.000 TL'si icin 232.500 TL, (iicret gelirlerinde 5.300.000 TL'nin 1.500.000 TL'si icin 367.500 TL), fazlasi % 35". Reviewed. -/
theorem anchor_TrGlobal_Y2026_Pit_wageTariffTL26 : TrGlobal.Y2026.Pit.wageTariffTL26 = TaxKernel.Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1500000, 3500), (5300000, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_5510.pdf.txt (sha256 8e17438e115b6cdd, offset 294501), in force: Law 5510 art. 82 (1) as in the mevzuat.gov.tr consolidated text (amended by Law 7566 of 4.12.2025): ceiling 9 x the floor (minimum wage); the 2026 minimum wage itself is not anchored here: "sigortalıların yaşlarına uygun asgarî ücretin otuzda biri, üst sınırı ise 16 yaşından büyük sigortalıların günlük kazanç alt sınırının 9 katı". Reviewed. -/
theorem anchor_TrGlobal_Y2026_Pit_ssCeiling26 : TrGlobal.Y2026.Pit.ssCeiling26 = 9 * TrGlobal.Y2026.Pit.minWage26 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_5510.pdf.txt (sha256 8e17438e115b6cdd, offset 294501), in force: Law 5510 art. 82 (1): ceiling 9 x the floor; 12 months; minimum wage 33 030,00 TL (model value, not anchored here): "sigortalıların yaşlarına uygun asgarî ücretin otuzda biri, üst sınırı ise 16 yaşından büyük sigortalıların günlük kazanç alt sınırının 9 katı". Reviewed. -/
theorem anchor_TrGlobal_Y2026_annualCeiling26 : TrGlobal.Y2026.annualCeiling26 = 12 * 9 * TrGlobal.Y2026.Pit.minWage26 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_otv3a_list_03072026_20261211.txt (sha256 1b0508f93375f926, offset 1266), in force: GİB ÖTV (III) sayılı liste, effective 3.7.2026 (cdn.gib.gov.tr 03072026_3sayili.pdf, SHA-256 3a0b3f32… as cited in the model), (A) cetveli: beer 14,4937 (63 %), wine 71,2692, sparkling 481,5146, vermouth 726,7254, vermouth <= 18 % 577,1023, fermented 157,2270, spirits 2.227,9277, rakı 1.980,3822 TL (x 10 000): "2203.00 Malttan üretilen biralar 63 14,4937 22.04 Taze üzüm şarabı (kuvvetlendirilmiş şaraplar dahil); üzüm şırası (20.09 0 71,2692 pozisyonunda yer alanlar hariç) (2204.10 köpüklü şaraplar ve 2204.30 diğer üzüm şıraları hariç) 2204.10 Köpüklü şaraplar 0 481,5146 22.05 Vermut ve diğer taze üzüm şarapları (bitkiler veya kokulu maddelerle 0 726,7254 aromalandırılmış) (2205.10.10.00.00, 2205.10.90.00". Reviewed. -/
theorem anchor_TrGlobal_Y2026_alk20260703 : TrGlobal.Y2026.alk20260703.beer = 144937 ∧ TrGlobal.Y2026.alk20260703.wine = 712692 ∧ TrGlobal.Y2026.alk20260703.sparkling = 4815146 ∧ TrGlobal.Y2026.alk20260703.vermouth = 7267254 ∧ TrGlobal.Y2026.alk20260703.vermouth18 = 5771023 ∧ TrGlobal.Y2026.alk20260703.fermented = 1572270 ∧ TrGlobal.Y2026.alk20260703.spirits = 22279277 ∧ TrGlobal.Y2026.alk20260703.raki = 19803822 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_otv3a_list_03072026_20261211.txt (sha256 1b0508f93375f926, offset 3437), in force: GİB ÖTV (III) sayılı liste, effective 3.7.2026 (cdn.gib.gov.tr 03072026_3sayili.pdf, SHA-256 3a0b3f32… as cited in the model), (B) cetveli 2402.20 cigarettes: 42 %, minimum 2,2953 per stick, specific 23,7404 per pack; second rule (from 3.7.2026) at 20 sticks: 100 TL -> minimum 20 x 2,2953 + 23,7404 = 69,6464 binds; 1 000 TL -> 42 % x 1 000 + 23,7404 = 443,7404 (whole TL down, the model's rounding): "(B) CETVELİ Asgari Maktu Vergi Maktu Vergi G.T.İ.P. NO Mal İsmi Oranı Vergi Tutarı (%) Tutarı (TL) (TL) 2402.10.00.00.11 Tütün içeren purolar 45 2,1643 3,1238 2402.10.00.00.12 Uçları açık purolar 45 2,1643 3,1238 2402.10.00.00.19 Sigarillolar 45 2,1643 3,1238 2402.20* Tütün içeren sigaralar 42 2,2953 23,7404". Reviewed. -/
theorem anchor_TrGlobal_Y2026_tobacco26 : ((TrGlobal.Y2026.tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) = 69 ∧ ((TrGlobal.Y2026.tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 1000, quantity := 20000 } {}) = 443 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ck10799_ocr.txt (sha256 619292fe7d7a4ac9, offset 14361), in force: Presidential Decision (CK) 10799 (ÖTV (III) list amounts in force 1.1.2026-2.7.2026), OCR of the saved official PDF: beer 12,4849, wine 61,3914, sparkling 414,7770, vermouth 626,0018, vermouth <= 18 % 497,1163, fermented 135,4355, spirits 1.919,1384, rakı 1.705,9025 TL (x 10 000): "2203.00 Malttan iiretilen biralar 63 12,4849 22.04 Taze iiziim sarabi (kuvvetlendirilmis saraplar dahil); tiziim surast (20.09 0 61.3914 pozisyonunda yer alanlar hari¢) (2204.10 képtikli saraplar ve 2204,30 diger tiziim iralari hari¢) 2204.10 Képikli saraplar 0 414.7770 22.05 Vermut ve diger taze iiziim saraplari (bitkiler veya kokulu maddelerle 0 626,0018 aromalandiriimis) (2205,10.10.00.00. 2205". Reviewed. -/
theorem anchor_TrGlobal_alk10799 : TrGlobal.alk10799.beer = 124849 ∧ TrGlobal.alk10799.wine = 613914 ∧ TrGlobal.alk10799.sparkling = 4147770 ∧ TrGlobal.alk10799.vermouth = 6260018 ∧ TrGlobal.alk10799.vermouth18 = 4971163 ∧ TrGlobal.alk10799.fermented = 1354355 ∧ TrGlobal.alk10799.spirits = 19191384 ∧ TrGlobal.alk10799.raki = 17059025 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_7338.pdf.txt (sha256 6cc279b473ae4a1a, offset 17917), in force: Veraset ve İntikal Vergisi Kanunu 7338 (mevzuat.gov.tr consolidation incl. Law 7582 of 21.5.2026; amounts in brackets set by VİVK Genel Tebliği No. 57, RG 31.12.2025 (5. Mük.), from 1.1.2026): art. 16 brackets: first 3.000.000, next 7.000.000, 15.000.000, 30.000.000, above 55.000.000 TL: "Veraset ve İntikal Vergisi aşağıda yazılı oranlar üzerinden alınır.10 Veraset yoluyla İvazsız intikallerde Matrah intikallerde vergi vergi oranı (yüzde) oranı (yüzde) İlk 10.000.000.000 lira (3.000.000 TL) için 1 10 Sonra 20.000.000.000 lira (7.000.000 TL) için 3 15 gelen Sonra 40.000.000.000 lira (15.000.000 TL) için 5 20 gelen Sonra 80.000.000.000 lira (30.000.000 TL) için 7 25 gelen Matrahın aş". Reviewed. -/
theorem anchor_TrGlobal_Y2026_vivkSched26 : TrGlobal.Y2026.vivkSched26 1 2 3 4 5 = TaxKernel.Schedule.ofUpper [(3000000, 1), (3000000 + 7000000, 2), (3000000 + 7000000 + 15000000, 3), (3000000 + 7000000 + 15000000 + 30000000, 4)] 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_7338.pdf.txt (sha256 6cc279b473ae4a1a, offset 2910), in force: Veraset ve İntikal Vergisi Kanunu 7338 (mevzuat.gov.tr consolidation incl. Law 7582 of 21.5.2026; amounts in brackets set by VİVK Genel Tebliği No. 57, RG 31.12.2025 (5. Mük.), from 1.1.2026): art. 4 (b) exemptions 2.907.136 TL (each descendant or spouse) and 5.817.845 TL (spouse without descendants); art. 16 inheritance rates 1 / 3 / 5 / 7 / 10 %: "füruğ ve eşten her birine isabet eden miras hisselerinin 400 000 000 lirası (2.907.136 TL) (füruğ bulunmaması halinde eşe isabet eden miras hissesinin 800 000 000 lirası (5.817.845);2 c) Örf ve adete göre verilmesi mütat bulunan hediye, cihaz, yüzgörümlüğü ve drahomalar (Gayrimenkuller hariç); ç) Bilümum sadakalar; d) (Değişik: 24/6/1994 - 4008/36 md.) İvazsız suretle vaki intikallerin 10 000 000 ". Reviewed. -/
theorem anchor_TrGlobal_Y2026_veraset26 : ((TrGlobal.Y2026.veraset26 false).classes.take 2).map (·.allowance) = [2907136, 5817845] ∧ (TrGlobal.Y2026.veraset26 false).classes.map (·.sched) = [TrGlobal.Y2026.vivkSched26 (1 * 100) (3 * 100) (5 * 100) (7 * 100) (10 * 100), TrGlobal.Y2026.vivkSched26 (1 * 100) (3 * 100) (5 * 100) (7 * 100) (10 * 100), TrGlobal.Y2026.vivkSched26 (1 * 100) (3 * 100) (5 * 100) (7 * 100) (10 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_7338.pdf.txt (sha256 6cc279b473ae4a1a, offset 3265), in force: Veraset ve İntikal Vergisi Kanunu 7338 (mevzuat.gov.tr consolidation incl. Law 7582 of 21.5.2026; amounts in brackets set by VİVK Genel Tebliği No. 57, RG 31.12.2025 (5. Mük.), from 1.1.2026): art. 4 (d) exemption 66.935 TL; art. 16 gift rates 10 / 15 / 20 / 25 / 30 %, half for transfers from parents, spouse and children: "İvazsız suretle vaki intikallerin 10 000 000 lirası (66.935 TL);2 e) (Değişik: 24/6/1994 - 4008/36 md.) Para ve mal üzerine düzenlenen yarışma ve çekilişler ile 14/3/2007 tarihli ve 5602 sayılı Şans Oyunları Hasılatından Alınan Vergi, Fon ve Payların Düzenlenmesi Hakkında Kanunda tanımlanan şans oyunlarında kazanılan ikramiyelerin 10 000 000 lirası (66.935 TL);23 f) Üçüncü maddenin (a) ve (b) fıkr". Reviewed. -/
theorem anchor_TrGlobal_Y2026_ivazsiz26 : TrGlobal.Y2026.ivazsiz26.classes.map (·.allowance) = [66935, 66935] ∧ TrGlobal.Y2026.ivazsiz26.classes.map (·.sched) = [TrGlobal.Y2026.vivkSched26 (10 * 100 / 2) (15 * 100 / 2) (20 * 100 / 2) (25 * 100 / 2) (30 * 100 / 2), TrGlobal.Y2026.vivkSched26 (10 * 100) (15 * 100) (20 * 100) (25 * 100) (30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_1319.pdf.txt (sha256 c5935d4847f88e11, offset 45351), in force: Emlak Vergisi Kanunu 1319 (mevzuat.gov.tr consolidation; amounts in brackets from EVK Genel Tebliği No. 88, from 1.1.2026) art. 44: binde 3 above 17.711.000, binde 6 above 26.567.000, binde 10 above 35.425.000 TL; rates in bp: "Değerli konut vergisine tabi mesken nitelikli taşınmazlardan değeri; 5.000.000 (17.711.000) TL ile 7.500.000 (26.567.000) TL arasında olanlar (bu tutar dahil) 5.000.000 (17.711.000) TL’yi aşan kısmı için (Binde 3) 10.000.000 (35.425.000) TL’ye kadar olanlar (bu tutar dahil) 7.500.000 (26.567.000) TL’si için 7.500 (26.568) TL, fazlası için (Binde 6) 10.000.000 (35.425.000) TL’den fazla olanlar 10.0". Reviewed. -/
theorem anchor_TrGlobal_Y2026_dkSched26 : TrGlobal.Y2026.dkSched26 = TaxKernel.Schedule.ofList [(0, 0), (17711000, 3 * 10000 / 1000), (26567000, 6 * 10000 / 1000), (35425000, 10 * 10000 / 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ck10799_ocr.txt (sha256 619292fe7d7a4ac9, offset 1360), in force: Cumhurbaşkanı Kararı 10799 (ÖTV (I) list amounts, OCR of the saved PDF): kurşunsuz benzin 95 oktan 14,8277 TL/l, 98 oktan 15,5437 TL/l; anchors the first window only (the CK 11822 windows are not saved): "Kursunsuz benzin 95 oktan (E10) 14,8277 Litre (igindeki kurgun miktar litrede 0,013 gramt gegmeyenler) (Oktami (RON) 95 veya daha fazla fakat 98'den az olanlar) 2710.12.45.00.18 | Digerleri 14,8277 Litre (igindeki kurgun miktar1 litrede 0,013 gram: gegmeyenler) (Oktans (RON) 98 veya daha fazla olanlar) 2710.12.49,00.11_| Kursunsuz benzin 98 oktan 15,5437". Reviewed. -/
theorem anchor_TrGlobal_Y2026_benzinWindows26 : (TrGlobal.Y2026.benzinWindows26.head?.map fun w => (w.2.2.1, w.2.2.2.1)) = some (148277, 155437) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ck10799_ocr.txt (sha256 619292fe7d7a4ac9, offset 2460), in force: Cumhurbaşkanı Kararı 10799 (ÖTV (I) list, OCR): motorin 13,9006 TL/l; first window only (CK 11606 windows not saved): "Motorin 13,9006 Litre". Reviewed. -/
theorem anchor_TrGlobal_Y2026_motorinWindows26 : (TrGlobal.Y2026.motorinWindows26.head?.map fun w => w.2.2.1) = some 139006 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_ck10995_notices_2026.txt (sha256 8de73f4e95595075, offset 531), in force: 2026: "Kurşunsuz benzin 95 oktan (İçindeki kurşun miktarı litrede 0,013 gramı geçmeyenler) (Oktanı (RON) 95 veya daha fazla fakat 98'den az 2710.12.45.00.13 12,5287 Litre". Reviewed.B. -/
-- provenance: statute (GİB notices under Presidential Decision 10995 of 4/3/2026, «Özel Tüketim Vergisi Tutarı (TL)», 53 notices saved in law/gib_ck10995_notices_2026.txt: per notice the amount printed for G.T.İ.P. 2710.12.45.00.13 «Kurşunsuz benzin 95 oktan» and 2710.12.49.00.12 «Kurşunsuz benzin 98 oktan», TL/Litre ×10 000, read by O5B from each PDF, in notice order; first notice «12,5287» and «13,2447»)
theorem anchor_tr_gib10995PetrolWindows : TrGlobal.Y2026.gib10995PetrolWindows.map (fun w => (w.2.2.1, w.2.2.2.1)) = [(125287, 132447), (111649, 118809), (102018, 109178), (82052, 89212), (100816, 107976), (89085, 96245), (75387, 82547), (61808, 68968), (61808, 68968), (38716, 45876), (52516, 59676), (52516, 59676), (37684, 44844), (64992, 72152), (53839, 60999), (30206, 37366), (17801, 24961), (35137, 42297), (35137, 42297), (35137, 42297), (8367, 15528), (28802, 35962), (63170, 70330), (51361, 58521), (64561, 71721), (64561, 71721), (64561, 71721), (64561, 71721), (89416, 96576), (75707, 82867), (75707, 82867), (75707, 82867), (75707, 82867), (75707, 82867), (75707, 82867), (62799, 69959), (53340, 60500), (53340, 60500), (42963, 50123), (42963, 50123), (42963, 50123), (42963, 50123), (42963, 50123), (42963, 50123), (42963, 50123), (79239, 86399), (76258, 83418), (71931, 79091), (67717, 74877), (60116, 67276), (60116, 67276), (53260, 60420), (44378, 51538)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gib_ck10995_notices_2026.txt (sha256 8de73f4e95595075, offset 1325), in force: 2026: "2710.19.43.00.11 (Ağırlık itibariyle kükürt oranı % 0,001'i geçmeyenler) Motorin 6,1166 Litre". Reviewed.B. -/
-- provenance: statute (GİB notices under Presidential Decision 10995 of 4/3/2026, 48 notices printing an amount for G.T.İ.P. 2710.19.43.00.11 «Motorin», TL/Litre ×10 000, read by O5B from each saved PDF text in notice order; first notice «6,1166»; «0,0000» notices give 0)
theorem anchor_tr_gib10995DieselWindows : TrGlobal.Y2026.gib10995DieselWindows.map (fun w => w.2.2.1) = [61166, 32733, 19368, 19368, 48048, 29037, 4812, 4812, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13503, 0, 0, 0, 45156, 20480, 20480, 51139, 61538, 73052, 73052, 73052, 73052, 62106, 55765, 29981, 47976, 47976, 22002, 12671, 12671, 0, 13494, 0, 0, 44368, 77468, 77468, 77468, 77468] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-28_harc98_ocr_p6.txt (sha256 7a6610e9af06fe1b, offset 4979), in force: 2026 (same tebliğ; fee per permit-year, rounded to the lira): "1 yila kadar (1 yil dahil) (Stire uzatimlart da her yil icin ayn miktarda harca tabidir.) 12.574,90". Reviewed.B. -/
-- provenance: statute (Harçlar Genel Tebliği Seri 98 (RG 31.12.2025): «12.574,90» TL per permit year, «her yıl için aynı miktarda»; 1 year: (1257490+50)/100 = 12575 TL (12 574,90 rounded); 3 years: (3*1257490+50)/100 = (3772470+50)/100 = 37725 TL (37 724,70 rounded))
theorem anchor_tr_permitFee26 : TrGlobal.Y2026.permitFee26 1 = 12575 ∧ TrGlobal.Y2026.permitFee26 3 = 37725 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-23_mtv58_ocr.txt (sha256 b1c9fb7f32520135, offset 5064), in force: 2026 (MTV Genel Tebliği Seri 58, RG 31.12.2025, art. 3(2) rate 18,95 % and art. 4 2026 tariffs; CK 10783 sets the rate at 18,95 %): "36-45 kisiye kadar 23.182 19.662 9.167 46 kisi ve yukaris1 27.811 23.182 13.876". Reviewed.B. -/
-- provenance: statute (MTV Genel Tebliği Seri 58 (RG 31.12.2025) md. 3(2) «%18,95 ... olarak belirlenmiştir», md. 4 (II) bus 46+ seats 1-6 years «27.811»; 2025 amount 23.381 (Seri 57, law/rg_20241230M2-6.txt) x 1,1895 = 27 811,69 -> 27 811; minibus 5.780 x 1,1895 = 6 875,31 -> «6.875»; (I) row 1 4.834 x 1,1895 = 5 750,04 -> «5.750»)
theorem anchor_tr_revalAmount : TrGlobal.Y2026.revalAmount 23381 = 27811 ∧ TrGlobal.Y2026.revalAmount 5780 = 6875 ∧ TrGlobal.Y2026.revalAmount 4834 = 5750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20251231M5-23_mtv58_ocr.txt (sha256 b1c9fb7f32520135, offset 2616), in force: 2026 (MTV Genel Tebliği Seri 58 art. 4 (I) value bands): "1-Otomobil, kaptikacti, arazi tasitlari ve benzerleri 309.100". Reviewed.B. -/
-- provenance: statute (MTV Genel Tebliği Seri 58 (RG 31.12.2025) md. 4 (I) row 1 value band «309.100'ü aşmayanlar»: 2025 band 259.900 x 1,1895 = 309 151,05, fractions of 100 TL dropped -> 309 100; last band 3.096.500 x 1,1895 = 3 683 286,75 -> 3 683 200 (tebliğ: 3.683.200))
theorem anchor_tr_revalValue : TrGlobal.Y2026.revalValue 259900 = 309100 ∧ TrGlobal.Y2026.revalValue 3096500 = 3683200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_ck9380_ocr.txt (sha256 68bacb8bae201c8d, offset 1028), in force: Cumhurbaşkanı Kararı 9380 (RG 31/12/2024 No. 32769), ÖTV (I) sayılı liste (A) cetveli, in force for 2025 to 2/7/2025 (2025 key table; the 2026 key uses Y2026.benzinWindows26 / motorinWindows26 with CK 10799, CK 11606 and CK 11822, re-read by A28 from the GİB copies): kurşunsuz benzin 95 oktan 11,9819, 98 oktan 12,5605, motorin 11,2327 TL/l; anchors the first window only (later windows: GİB list (I)(A) 3/7/2025 and CK 10799, compared equal in the docstring of Consumption.lean): "Kursunsuz benzin 95 oktan 11,9819 Litre (icindeki kurgun miktar1 litrede 0,013 gram gecmeyenler) = 2710.12.45.00.13 | Kursunsuz benzin 95 oktan (E10 11,9819 Litre (igindeki kursun miktart litrede 0,013 gram: gegmeyenler) = 2740.12.45.00.18 | Digerleri 11,9819 Litre (igindeki kursun miktart litrede 0,013 gram: gecmeyenler) SES 2710.12.49.00.11 | Kurgunsuz benzin 98 oktan 12,5605 Litre (Iigindeki ku". Reviewed. -/
theorem anchor_TrGlobal_yakitWindows : (TrGlobal.yakitWindows.head?.map fun w => (w.2.2.1, w.2.2.2.1, w.2.2.2.2)) = some (119819, 125605, 112327) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_5520.pdf.txt (sha256 83919f6ae6764743, offset 113074), in force: 2026: "MADDE 30- (1) Dar mükellefiyete tâbi kurumların aşağıdaki kazanç ve iratları üzerinden, bu kazanç ve iratları avanslar da dahil olmak üzere nakden veya hesaben ödeyen veya tahakkuk ettirenler tarafından % 15 oranında kurumlar vergisi kesintisi yapılır". Reviewed.B. -/
-- provenance: statute (KVK 5520 art. 30(1), mevzuat.gov.tr text, PDF metadata 2026-07-31: «... tahakkuk ettirenler tarafından % 15 oranında kurumlar vergisi kesintisi yapılır» -> 1500 bp for the non-royalty rules; royalty 20 % rests on Decision 2009/14593, not anchored here)
theorem anchor_tr_whtNonResident : (TrGlobal.whtNonResident.rules.filter (fun r => r.kind != .royalty)).map (·.rateBp) = [1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_gib_madde_197.json (sha256 02bd8a7c05745258, offset 69786), in force: Law 197 art. 5 fourth paragraph (Law 7103 art. 18), in force 2026: "a) 70 kW'ı geçmeyenler 1, 2, 3 satır numaralarında,". Reviewed.B. -/
-- provenance: statute (Law 197 art. 5 (4): only-electric cars by motor power «a) 70 kW'ı geçmeyenler 1, 2, 3 satır numaralarında, b) 70 kW'ı geçen fakat 85 kW'ı geçmeyenler 4, 5, 6 ... ı) 240 kW'ı geçenler 19, 20 satır numaralarında ... %25'i»: 20 rows at 2500 bp with kW bands 70/85/105/120/150/180/210/240, open top = -1)
theorem anchor_tr_mtvEV : TrGlobal.mtvEV.map (fun r => (r.multiplierBp, r.when.head?.map fun w => (w.2.1, w.2.2))) =
  [(2500, some (-1, 70)), (2500, some (-1, 70)), (2500, some (-1, 70)), (2500, some (70, 85)), (2500, some (70, 85)), (2500, some (70, 85)),
   (2500, some (85, 105)), (2500, some (85, 105)), (2500, some (105, 120)), (2500, some (105, 120)), (2500, some (120, 150)), (2500, some (120, 150)),
   (2500, some (150, 180)), (2500, some (150, 180)), (2500, some (180, 210)), (2500, some (180, 210)), (2500, some (210, 240)), (2500, some (210, 240)),
   (2500, some (240, -1)), (2500, some (240, -1))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_gib_madde_197.json (sha256 02bd8a7c05745258, offset 71540), in force: Law 197 art. 5 fifth paragraph (Law 7103 art. 18), in force 2026: "a) 6 kW'ı geçen fakat 15 kW'ı geçmeyenler bu bölümün birinci satırında,". Reviewed.B. -/
-- provenance: statute (Law 197 art. 5 (5): only-electric motorcycles «a) 6 kW'ı geçen fakat 15 kW'ı geçmeyenler bu bölümün birinci satırında», b) 15-40, c) 40-60, d) over 60 kW, «%25'i»; up to 6 kW: a row with no amount (multiplier 10000 on nothing); open top = -1)
theorem anchor_tr_mtvMEV : TrGlobal.mtvMEV.map (fun r => (r.multiplierBp, r.when.head?.map fun w => (w.2.1, w.2.2))) =
  [(10000, some (-1, 6)), (2500, some (6, 15)), (2500, some (15, 40)), (2500, some (40, 60)), (2500, some (60, -1))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rg_20241230M2-6.txt (sha256 846853c995d08ed6, offset 4453), in force: 2025 key (MTV Genel Tebliği Seri 57, RG 30.12.2024, art. 4 (II)); the 2026 amounts are these x 1,1895 via Y2026.revalAmount (anchored to Seri 58): "36-45 kişiye kadar 19.489 16.530 7.707 46 kişi ve yukarısı 23.381 19.489 11.666". Reviewed.B. -/
-- provenance: statute (MTV Genel Tebliği Seri 57 (RG 30.12.2024) md. 4 (II) 2025 amounts, ages 1-6 / 7-15 / 16+: minibüs 5.780 3.817 1.862; otobüs ≤25 14.603 8.720 3.817; 26-35 17.513 14.603 5.780; 36-45 19.489 16.530 7.707; «46 kişi ve yukarısı 23.381 19.489 11.666»)
theorem anchor_tr_mtvIIordinary : TrGlobal.mtvIIordinary.map (fun r => r.parts.map fun p => (p.2.amount 0, p.2.amount 10, p.2.amount 15)) = [[(5780, 3817, 1862)], [(14603, 8720, 3817)], [(17513, 14603, 5780)], [(19489, 16530, 7707)], [(23381, 19489, 11666)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tr_gib_madde_197.json (sha256 02bd8a7c05745258, offset 16474), in force: Law 197 art. 6 third paragraph (added by Law 7103 art. 19, 21.3.2018), in force 2026: "sadece elektrik motoru olanlar, bu taşıtlara ilişkin tarifede yaşları itibarıyla yer alan vergi tutarlarının %25'i oranında vergilendirilir.". Reviewed.B. -/
-- provenance: statute (Law 197 art. 6 (3): (II) taşıtlardan «sadece elektrik motoru olanlar ... vergi tutarlarının %25'i oranında vergilendirilir» -> 2500 bp on each of the 5 minibus/bus rows)
theorem anchor_tr_mtvIIelectric : TrGlobal.mtvIIelectric.map (·.multiplierBp) = [2500, 2500, 2500, 2500, 2500] := by decide
