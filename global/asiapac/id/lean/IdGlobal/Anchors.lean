import IdGlobal.Consumption
import IdGlobal.Corporate
import IdGlobal.Social

/-!
# IdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uu7_2021_hpp_pasal3_gl_20211029.txt (sha256 dfbd924785e154b8, offset 31019), in force: UU 7/2021 (HPP) Pasal 3 replacing UU PPh Pasal 7 / 17 (in force 29.10.2021; OCR text of the JDIH Setneg PDF in lexifina/indonesia-law@8a01046; no later amendment of these points held): Pasal 17 (1) b: 22 % from tax year 2022: "b. Wajib Pajak badan dalam negeri dan bentuk usaha tetap sebesar 22o/o (dua puluh dua persen) yang mulai berlaku pada tahun pajak 2022.". Reviewed. -/
theorem anchor_IdGlobal_Corporate_cit : IdGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/id_pmk97_2024_cht.txt (sha256 54927302da94c2f3, offset 13935), in force: PMK 97/2024 Lampiran I (tarif cukai hasil tembakau), in force 1.1.2025 and unchanged for 2026: SKM II Rp746 per stick, SKT/SPT IA Rp483 above Rp2.170 HJE, II Rp378 between Rp1.554 and Rp2.170, SKM I Rp1.231 etc. (model rows perUnitNum,minUnitPrice,maxUnitPrice, -1 = no bound): "Paling rendah Rp 2.375,00 Rp 1.231,00 1. SKM II Paling rendah Rp 1.485,00 Rp 746,00". Reviewed. -/
theorem anchor_IdGlobal_Consumption_idTobacco_o7 : (IdGlobal.Consumption.idTobacco.map (fun r => (r.perUnitNum, r.minUnitPrice, r.maxUnitPrice))) = [(746, -1, -1), (1336, -1, -1), (794, -1, -1), (483, 2170, -1), (378, 1554, 2170), (223, -1, -1), (122, -1, -1), (1231, -1, -1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/id_pmk160_2023_cukai_ea_mmea.txt (sha256 638436721836d3f7, offset 0), in force: PMK 160/2023 Pasal 10 and Lampiran II (MMEA tarif per liter), in force 1.1.2024 and unchanged for 2026: golongan A (to 5 %) Rp16.500, B (5-20 %) Rp42.500, C (20-55 %) Rp101.000 per litre, same for domestic and import (OCR 'l' = 1); abv bounds in basis points: "A Sampai dengan 5% Rpl6.500,00 Rpl6.500,00". Reviewed. -/
theorem anchor_IdGlobal_Consumption_idMmea_o7 : (IdGlobal.Consumption.idMmea.map (fun r => (r.perUnitNum, r.minAbvBp, r.maxAbvBp))) = [(16500, -1, 500), (42500, 500, 2000), (101000, 2000, 5500), (16500, -1, 500), (42500, 500, 2000), (101000, 2000, 5500), (16500, -1, 500), (42500, 500, 2000), (101000, 2000, 5500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/id_pp46_2015.txt (sha256 8345590b4924bd28, offset 44299), in force: PP 46/2015 Pasal 18 and Lampiran (JHT iuran for bukan penerima upah: 2 % of the bracket's nominal income), in force 2026 (copy from jdih.kemnaker.go.id); tests at bracket edges: <=1 099 999 -> 20 000; 1 100 000 -> 24 000; 2 700 000 -> 59 000; 8 200 000 -> 174 000; 20 200 000 -> 414 000: "Sampai dengan 1.099.000 1.000.000 20.000 1.100.000 - 1.299.000 1.200.000 24.000". Reviewed. -/
theorem anchor_IdGlobal_Social_bpuMonthly_o7 : [IdGlobal.Social.bpuMonthly 1099999, IdGlobal.Social.bpuMonthly 1100000, IdGlobal.Social.bpuMonthly 2699999, IdGlobal.Social.bpuMonthly 2700000, IdGlobal.Social.bpuMonthly 8199999, IdGlobal.Social.bpuMonthly 8200000, IdGlobal.Social.bpuMonthly 9234567, IdGlobal.Social.bpuMonthly 20199999, IdGlobal.Social.bpuMonthly 20200000] = [20000, 24000, 52000, 59000, 159000, 174000, 194000, 394000, 414000] := by decide
