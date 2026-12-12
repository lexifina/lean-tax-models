import JpGlobal.Pit
import JpGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead

-- input (L024, reviewer D2, 2026-12-11): global/asiapac/jp/lean/JpGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Japan 2026 (令和8年分): the PIT line (the 1.x model copied by y2026/tools/pit_copy.py to `JpGlobal/Y2026/Pit/`,
namespace `JpTax26`; the 2026 parameters patched by y2026/build/b3/jp_patch26.py, each marked `-- Y2026`)

`copyLine` reads the year from the line (the copy check: every year but 2026 is the 1.x line, byte for byte);
`pitLine26` is the 2026 model's PIT (year 2026 whatever the line says). Builder 3. -/

namespace JpGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  let h := { JpTax26R.parseHousehold j with oecd := args.contains "--oecd" }
  JpTax26R.resultJson h (JpTax26.compute h)

def pitLine26 (args : List String) (j : Json) : Json :=
  -- model review, 2 Dec 2026 (BL-JP-1): 雇用保険法 第4条第1項, 第6条: a worker is insured unless one of the exclusions of 第6条
  -- holds (under 20 hours a week, under 31 days, students ...); a wage row that states no exclusion is read as an
  -- ordinary insured worker: employee share 5.5/1000 to March 2026, 5/1000 from April (徴収法 第12条, 第31条).
  -- `employmentInsuranceStatus` = "excluded" still switches the premium off.
  let h := { JpTax26R.parseHousehold j with oecd := args.contains "--oecd", year := 2026, ordinaryEmployeeEstimate := true, socialPaid := (TaxKernel.K.«jpNationalPensionPaidAmounts».arr j).toList.map (fun x => (fromJson? x : Except String Int).toOption.getD 0) }
  let h := { h with retirementForBasic := if h.oecd then 0 else Cover.pensionRetirementForBasic j }
  JpTax26R.resultJson h (JpTax26.compute h)

def evidence : String :=
  "令和8年分: 所得税法 86①一 620,000, 28③一 (permanent minimum690,000), 別表第五 and 措置法29の4①② (annual2026/2027 minimum740,000; NTA1410/May2026Q&A), 措置法 41の16の2①一 (+420,000 to 4.89 m, +50,000 to 6.55 m), 令和8年法律第12号 附則 (令和八年分以後); 協会けんぽ 東京 令和8年度 4.925 %, 介護 0.81 %, 子ども・子育て支援金 0.115 % from April, 雇用保険 5/1000 from April (research jp.json pit, errata 2026-11-22, A); 配偶者/扶養 limits62万 (所得税法2①33/34; FY2027地方税法23①7/9・292①7/9 on2026income), ひとり親child62万 (所得税法施行令11の2②; FY2027地方税法施行令7の2の2②/46の2の2②); 児童手当 and 標準報酬 caps kept from2025 (B; not refreshed by the family tax review)"

/- Annual2026 salary: SpecialTaxMeasuresAct29-4(1),(2), NTA1410, May2026Q&A.
   "七十四万円"; 741,000–2,190,999: receipts minus740,000;
   2,191,000–2,192,999:1,451,000; 2,193,000–2,195,999:1,453,000;
   2,196,000–2,199,999:1,456,000. Income2025 retains its own650,000 minimum. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard JpTax26.kyuyoShotoku2026 740999 = 0 ∧ JpTax26.kyuyoShotoku2026 741000 = 1000
#guard JpTax26.kyuyoShotokuY 2026 2000000 = 1260000 ∧ JpTax.kyuyoShotokuY 2025 2000000 = 1320000
#guard JpTax26.kyuyoShotoku2026 2191000 = 1451000 ∧ JpTax26.kyuyoShotoku2026 2193000 = 1453000
#guard JpTax26.kyuyoShotoku2026 2196000 = 1456000 ∧ JpTax26.kyuyoShotoku2026 2200000 = 1460000
#guard JpTax26.kyuyoShotokuY 2025 2000000 = JpTax.kyuyoShotokuY 2025 2000000
/- 基礎控除: 1,040,000 to 合計所得 4.89 m, 670,000 to 6.55 m, 620,000 above (2025: 680,000 at 4.89 m; 580,000 above 6.55 m). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard JpTax26.kisoKojoY 2026 4890000 = 1040000 ∧ JpTax26.kisoKojoY 2026 4890001 = 670000 ∧ JpTax26.kisoKojoY 2026 6550001 = 620000
#guard JpTax.kisoKojoY 2025 4890000 = 680000 ∧ JpTax.kisoKojoY 2025 6550001 = 580000
/- Rates by month: April 2026 health 9.85 % + 0.23 % (2025: 9.91 %); 介護 March 11.47 %; 雇用保険 April 5/1000 (2025: 5.5). -/
#guard JpTax26.healthRateY 2026 4 false = 10080 ∧ JpTax.healthRateY 2025 4 false = 9910 ∧ JpTax26.healthRateY 2026 3 true = 11470
#guard JpTax26.koyoRateY 2026 4 = 500 ∧ JpTax.koyoRateY 2025 4 = 550 ∧ JpTax26.koyoRateY 2026 3 = 550

def jw (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (35 : Nat)), ("wages", w)]])]
/- Through the line: 5 m of wages pays less income tax in 2026 (higher 基礎控除); no income, nothing in either year. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (jw 5000000)) < jsonIncomeTax (JpGlobal.pitLine [] (jw 5000000))
#guard jsonIncomeTax (pitLine26 [] (jw 0)) = jsonIncomeTax (JpGlobal.pitLine [] (jw 0))

end JpGlobal.Y2026
