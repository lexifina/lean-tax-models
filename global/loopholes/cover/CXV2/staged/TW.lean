namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Taiwan (所得稅法; law.moj.gov.tw) -/

def twRules (std : Int) : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "受扶養親屬之所得合併申報",
    statute := "所得稅法 第15條第1項 (納稅義務人、配偶及受扶養親屬之所得，應由納稅義務人合併申報課徵)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.add "interest" .pit] },
  { key := "homeLoanInterest", who := .household, name := "購屋借款利息列舉扣除",
    statute := "所得稅法 第17條第1項第2款第2目之4 (自用住宅購屋借款利息，每一申報戶以一屋為限，每年不超過30萬元，應減除儲蓄投資特別扣除額 (最高27萬元)); 列舉扣除與標準扣除擇一 (標準扣除額 114年度13.1萬元、115年度13.6萬元，有配偶者加倍)",
    taxable := fun h _ => pos (min (pos (num h "homeLoanInterest" - min (num h "interest") 270000)) 300000
      - (if flag h "married" then 2 * std else std)), acts := [.deduct] } ]

/-- 標準扣除額: 114年度 131,000 (有配偶 262,000), 115年度 136,000 (272,000). -/
def rules25 : List Rule := twRules 131000
def rules26 : List Rule := twRules 136000
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
