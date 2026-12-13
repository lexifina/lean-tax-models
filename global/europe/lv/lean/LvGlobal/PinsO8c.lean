import LvGlobal.Y2026.Pit.Basic

/-! # LV pins (O8C): exact-value tests of 2026 literal sites; expected values from the statute and hand arithmetic
(amounts in euro cents). Law texts: lv/law/iin_2026-07-01.txt (sha8 e4134e3d, likums "Par iedzīvotāju ienākuma
nodokli"), lv/law/vsapl_2026-07-01.txt (sha8 adf1bfda), exchange/law/LV/lv_reg786_2026.html (MK 786, sha256 07c988c0),
exchange/law/LV/lv_solidarity_2026_adj35.html (sha8 047fe101), exchange/law/LV/mun_selected_2026-01-01.html.gz
(Mikrouzņēmumu nodokļa likums, sha256 c5dfcb16). Unread here: microCap 50000, citRate 20 % (not on these paths). -/

namespace LvGlobal.PinsO8c
open LvTax26

-- provenance: statute (IIN 10(1.3), sha8 e4134e3d: «nedrīkst pārsniegt 50 procentus ... bet ne vairāk kā 600 euro»: vsaoi 10.5 % x 4,012,345 = 421,296.2 -> 421,296; + 660,000 (55,000 x 12) + min(123,456, 60,000) = 1,141,296)
#guard (personRes {wages := 4012345, donations := 123456, year := 2026} 0).deductions == 1141296
-- provenance: statute (IIN 15 pants 25.5 %: 2550 x (4,012,345 - 1,141,296) / 10000 = 2550 x 2,871,049 / 10000 = 732,117.495 -> 732,117)
#guard (personRes {wages := 4012345, donations := 123456, year := 2026} 0).iin == 732117
-- provenance: statute (IIN 10(1.3) 50 % limb: 10,500 + 660,000 + min(80,000, 60,000, 50 % x 100,000 = 50,000) = 720,500)
#guard (personRes {wages := 100000, donations := 80000, year := 2026} 0).deductions == 720500
-- provenance: statute (IIN 10(1.9), sha8 e4134e3d: «10 procentus no maksātāja gada ienākuma ... bet ne vairāk kā 4000 euro gadā»: 421,296 + 660,000 + min(400,500, 401,234.5, 400,000) = 1,481,296)
#guard (personRes {wages := 4012345, pensionContrib := 400500, year := 2026} 0).deductions == 1481296
-- provenance: statute (IIN 10(1.9) 10 % limb: vsaoi 10.5 % x 3,012,345 = 316,296.2 -> 316,296; + 660,000 + 10 % x 3,012,345 = 301,234.5 -> 301,235; = 1,277,531)
#guard (personRes {wages := 3012345, pensionContrib := 345678, year := 2026} 0).deductions == 1277531
-- provenance: statute (IIN 15(6), sha8 e4134e3d: «Nodokļa likmi 10 procentu apmērā piemēro»: 10 % x 1,234,567 = 123,456.7 -> 123,457)
#guard (personRes {rent := 1234567, year := 2026} 0).rentTax == 123457
-- provenance: statute (IIN PN 164, sha8 e4134e3d: «piemērojot maksātāja ieņēmumiem 25 procentu likmi»: 25 % x 3,456,789 = 864,197.25 -> 864,197; PN 171 «80 procentus attiecina uz valsts sociālās apdrošināšanas»: 80 % x 864,197 = 691,357.6 -> 691,358; iin share 864,197 - 691,358 = 172,839)
#guard (let r := personRes {se := 3456789, regime := 2, year := 2026} 0; (r.royaltyIin, r.royaltySoc, r.seSoc)) == (172839, 691358, 0)
-- provenance: statute (Mikrouzņēmumu nodokļa likums 6. pants, sha256 c5dfcb16: «Mikrouzņēmumu nodokļa likme ir 25 procenti»: 25 % x 3,456,789 = 864,197.25 -> 864,197)
#guard (personRes {se := 3456789, regime := 1, year := 2026} 0).micro == 864197
-- provenance: statute (MK 786 p.3, sha256 07c988c0: «20,77 % un 9,25 %»: pensioner employee 9.25 % x 4,012,345 = 371,141.9 -> 371,142)
#guard (personRes {wages := 4012345, pensioner := true, year := 2026} 0).vsaoi == 371142
-- provenance: statute (MK 786 p.9: «pašnodarbinātajam ir 31,07 %»; VSAOI law line 302 «10 procentu apmērā» above min wage: 31.07 % x 936,000 = 290,815.2 + 10 % x 2,520,789 = 252,078.9; sum 542,894.1 -> 542,894)
#guard (personRes {se := 3456789, year := 2026} 0).seSoc == 542894
-- provenance: statute (MK 786 p.10: «29,36 %»: 29.36 % x 936,000 = 274,809.6 + 252,078.9 = 526,888.5 -> 526,889)
#guard (personRes {se := 3456789, sePensionAge := true, year := 2026} 0).seSoc == 526889
-- provenance: statute (VSAOI law line 302, sha8 adf1bfda: income below the minimum: «10 procentu apmērā»: 10 % x 456,789 = 45,678.9 -> 45,679)
#guard (personRes {se := 456789, year := 2026} 0).seSoc == 45679
-- provenance: statute (VSAOI line 327 cap 105,300 EUR x 10.5 % = 1,105,650; Solidaritātes nodokļa likums 6.1 «25 procenti», employee part 10.5 % x 2,926,789 = 307,312.8 -> 307,313; 6.2 «10 procentpunktu apmērā» IIN share 292,679; deductions 1,105,650 + 307,313 - 292,679 + 660,000 = 1,780,284; iin (2550 x 10,530,000 + 3300 x 2,926,789 - 2550 x 1,780,284)/10000 = 3,197,017.95 -> 3,197,018)
#guard (let r := personRes {wages := 13456789, year := 2026} 0; (r.vsaoi, r.solid, r.deductions, r.iin)) == (1105650, 307313, 1780284, 3197018)

end LvGlobal.PinsO8c
