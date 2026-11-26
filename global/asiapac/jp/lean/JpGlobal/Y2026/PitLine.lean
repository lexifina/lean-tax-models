import JpGlobal.Pit
import JpGlobal.Y2026.Pit.Legacy

/-! # Japan 2026 (令和8年分): the PIT line (the 1.x model,
namespace `JpTax26`; the 2026 parameters patched, each marked `-- Y2026`)

`copyLine` reads the year from the line (the copy check: every year but 2026 is the 1.x line, byte for byte);
`pitLine26` is the 2026 model's PIT (year 2026 whatever the line says). -/

namespace JpGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  let h := { JpTax26R.parseHousehold j with oecd := args.contains "--oecd" }
  JpTax26R.resultJson h (JpTax26.compute h)

def pitLine26 (args : List String) (j : Json) : Json :=
  let h := { JpTax26R.parseHousehold j with oecd := args.contains "--oecd", year := 2026 }
  JpTax26R.resultJson h (JpTax26.compute h)

def evidence : String :=
  "令和8年分: 所得税法 86①一 620,000, 28③一 (minimum 690,000) and 別表第五 (e-Gov 2026-12-31 version), 措置法 41の16の2①一 (+420,000 to 4.89 m, +50,000 to 6.55 m), 令和8年法律第12号 附則 (令和八年分以後); 協会けんぽ 東京 令和8年度 4.925 %, 介護 0.81 %, 子ども・子育て支援金 0.115 % from April, 雇用保険 5/1000 from April (pit, errata 2026-11-22); 配偶者/扶養 limits, 児童手当 and 標準報酬 caps kept from 2025"

/- 給与所得 (別表第五 2026): 0 below 691,000; 2,000,000 -> 1,310,000 (2025: 1,320,000); from 2,036,000 as in 2025. -/
#guard JpTax26.kyuyoShotoku2026 690999 = 0 ∧ JpTax26.kyuyoShotoku2026 691000 = 1000
#guard JpTax26.kyuyoShotokuY 2026 2000000 = 1310000 ∧ JpTax.kyuyoShotokuY 2025 2000000 = 1320000
#guard JpTax26.kyuyoShotokuY 2026 2030000 = 1338000 ∧ JpTax26.kyuyoShotokuY 2026 2036000 = JpTax.kyuyoShotokuY 2025 2036000
#guard JpTax26.kyuyoShotokuY 2025 2000000 = JpTax.kyuyoShotokuY 2025 2000000
/- 基礎控除: 1,040,000 to 合計所得 4.89 m, 670,000 to 6.55 m, 620,000 above (2025: 680,000 at 4.89 m; 580,000 above 6.55 m). -/
#guard JpTax26.kisoKojoY 2026 4890000 = 1040000 ∧ JpTax26.kisoKojoY 2026 4890001 = 670000 ∧ JpTax26.kisoKojoY 2026 6550001 = 620000
#guard JpTax.kisoKojoY 2025 4890000 = 680000 ∧ JpTax.kisoKojoY 2025 6550001 = 580000
/- Rates by month: April 2026 health 9.85 % + 0.23 % (2025: 9.91 %); 介護 March 11.47 %; 雇用保険 April 5/1000 (2025: 5.5). -/
#guard JpTax26.healthRateY 2026 4 false = 10080 ∧ JpTax.healthRateY 2025 4 false = 9910 ∧ JpTax26.healthRateY 2026 3 true = 11470
#guard JpTax26.koyoRateY 2026 4 = 500 ∧ JpTax.koyoRateY 2025 4 = 550 ∧ JpTax26.koyoRateY 2026 3 = 550

def jw (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (35 : Nat)), ("wages", w)]])]
/- Through the line: 5 m of wages pays less income tax in 2026 (higher 基礎控除); no income, nothing in either year. -/
#guard jsonIncomeTax (pitLine26 [] (jw 5000000)) < jsonIncomeTax (JpGlobal.pitLine [] (jw 5000000))
#guard jsonIncomeTax (pitLine26 [] (jw 0)) = jsonIncomeTax (JpGlobal.pitLine [] (jw 0))

end JpGlobal.Y2026
