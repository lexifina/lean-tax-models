namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Viet Nam (2025: Law on PIT 04/2007/QH12, Circular 40/2021/TT-BTC, Circular 111/2013/TT-BTC; 2026: Law on PIT 109/2025/QH15, Law 09/2026/QH16, Decrees 68/2026/NĐ-CP, 141/2026/NĐ-CP, 253/2026/NĐ-CP; congbao.chinhphu.vn) -/

def vnRate (a : Json) : Int := if str a "businessActivity" == "goods" then 50 else 200

def vnCite (y26 : Bool) (c25 c26 : String) : String := if y26 then c26 else c25

def vn26Turnover (a : Json) : Bool :=
  let r := num a "businessRevenue"
  r > 1000000000 && r ≤ 3000000000 && (flag a "simplifiedRegime" || !has a "businessCosts")

def vn26ProfitRate (r : Int) : Int :=
  if r ≤ 3000000000 then 1500 else if r ≤ 50000000000 then 1700 else 2000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue",
    statute := "Law on PIT 04/2007/QH12 art. 10; Circular 40/2021/TT-BTC arts. 4, 10 and Appendix I (revenue up to VND 100 million a year exempt; above VND 100 million, 0.5 % on distribution of goods, 2 % on services on total revenue)",
    taxable := fun a _ => let r := num a "businessRevenue"; if r > 100000000 then bp r (vnRate a) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Circular 111/2013/TT-BTC art. 2 (2) (đ) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 04/2007/QH12 art. 4 (7) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 04/2007/QH12 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "PIT of a household business on revenue above VND 1 billion",
    statute := "Law on PIT 109/2025/QH15 art. 7 (1), (3); Law 09/2026/QH16 art. 1; Decree 68/2026/NĐ-CP art. 4 as amended by Decree 141/2026/NĐ-CP art. 1 (1), art. 3 (from 1 Jan 2026: revenue up to VND 1 billion exempt; up to VND 3 billion on turnover option, 0.5 % goods / 2 % services on the excess above VND 1 billion)",
    taxable := fun a _ => let r := num a "businessRevenue"; if vn26Turnover a then bp (pos (r - 1000000000)) (vnRate a) else 0,
    acts := [.flat "PIT on household business revenue" 10000] },
  { key := "businessRevenue", who := .adult, name := "PIT of an individual business on net profit",
    statute := "Law on PIT 109/2025/QH15 art. 7 (2); Decree 141/2026/NĐ-CP art. 1 (1) (revenue above VND 1 billion on profit method or above VND 3 billion: 15 % up to VND 3 bn, 17 % to VND 50 bn, 20 % above)",
    taxable := fun a _ => let r := num a "businessRevenue";
      if r > 1000000000 && !vn26Turnover a then bp (pos (r - num a "businessCosts")) (vn26ProfitRate r) else 0,
    acts := [.flat "PIT on business profit" 10000] },
  { key := "employerHousingValue", who := .adult, name := "Housing provided by the employer",
    statute := "Decree 253/2026/NĐ-CP art. 5 (2) (h) (rent of housing paid by the employer is taxable up to 15 % of total taxable employment income excluding housing)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's interest",
    statute := "Law on PIT 109/2025/QH15 art. 4 (6) (interest on deposits at credit institutions is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own PIT on wages",
    statute := "Law on PIT 109/2025/QH15 art. 2, art. 3 (2)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
