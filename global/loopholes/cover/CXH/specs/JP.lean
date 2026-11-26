namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Japan (e-Gov 法令検索: 所得税法, 租税特別措置法) -/

def rules25 : List Rule := [
  { key := "farmIncome", who := .adult, name := "事業所得 (農業)",
    statute := "所得税法 27条 (農業から生ずる所得は事業所得), 37条",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "事業所得",
    statute := "所得税法 27条 (事業所得: 総収入金額から必要経費を控除), 37条",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .income] },
  { key := "terminationPayment", who := .adult, name := "退職所得 (分離課税)",
    statute := "所得税法 30条 (退職所得控除: 勤続20年まで1年40万円、超える部分70万円; 2分の1; 特定役員・短期退職手当等), 89条, 201条; 地方税法 50条の2, 328条",
    taxable := fun a _ => num a "terminationPayment", acts := [.alias "retirementAllowance"] },
  { key := "retirementLumpSum", who := .adult, name := "確定拠出年金等の一時金 (退職所得とみなす)",
    statute := "所得税法 31条 (確定給付企業年金・確定拠出年金の一時金は退職手当等とみなす), 30条",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.alias "retirementAllowance"] },
  { key := "employerPensionContribution", who := .adult, name := "企業型確定拠出年金の事業主掛金 (拠出限度額超)",
    statute := "所得税法施行令 64条 1項 (事業主掛金は給与所得に含めない); 確定拠出年金法 20条, 同法施行令 11条 (月額55,000円)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - 660000), acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "ストックオプション等の経済的利益",
    statute := "所得税法 28条, 所得税法施行令 84条 (権利行使時の経済的利益は給与所得); 租税特別措置法 29条の2 (税制適格ストックオプション: 行使時課税なし)",
    taxable := fun a _ => if flag a "employeeShareScheme" then 0 else num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "homeLoanBalance", who := .household, name := "住宅借入金等特別控除",
    statute := "租税特別措置法 41条 (年末残高の0.7%、借入限度額は住宅の区分による)",
    taxable := fun h _ => num h "homeLoanBalance", acts := [.alias "mortgageBalance"] },
  { key := "childInvestmentIncome", who := .child, name := "子の利子・配当 (本人課税)",
    statute := "所得税法 5条 (居住者は納税義務者), 23条, 24条; 租税特別措置法 3条 (利子の源泉分離課税 15.315%)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "子の給与所得 (本人課税)",
    statute := "所得税法 5条, 28条 (給与所得); 56条 (生計を一にする親の事業から受ける対価は子の所得の計算上ないものとみなす)",
    taxable := fun c _ => if flag c "childEmployedByParent" then 0 else num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "生計を一にする親族への給与 (事業所得の必要経費不算入)",
    statute := "所得税法 56条 (生計を一にする親族に支払う対価は必要経費に算入しない; 57条 青色事業専従者給与の特例は届出が必要、適用しない)",
    taxable := fun c _ => num c "childEarnings", acts := [] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Dividends on listed shares held in a tax-exempt account",
    statute := "租税特別措置法 第九条の八（非課税口座内の少額上場株式等に係る配当所得の非課税：非課税口座内上場株式等の配当等については、所得税を課さない）、第三十七条の十四",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "dividends")), acts := [.add "dividends" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "贈与・相続・遺贈により取得した資産の取得費",
    statute := "所得税法 60条 1項 1号 (贈与、相続又は遺贈により取得した資産は、前所有者の取得費と取得時期を引き継ぐ)",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "法人に対する資産の贈与 (時価による譲渡とみなす) と寄附金控除",
    statute := "所得税法 59条 1項 1号 (法人への贈与は時価で譲渡したものとみなす), 78条 (寄附金控除); 租税特別措置法 40条 (国税庁長官の承認による非課税は適用しない)",
    rw := charityRw false true } ]

def disp26 : List DispRule := disp25

end __NS__
