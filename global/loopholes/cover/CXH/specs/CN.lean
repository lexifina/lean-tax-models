namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## China (个人所得税法 2018; 财政部 税务总局公告2023年第25号, 公告2024年第2号; 国发〔2018〕41号, 国发〔2023〕13号) -/

/-- 综合所得年度税率表 (个人所得税法 附表一) -/
def cnBands : List (Int × Int) :=
  [(0, 300), (36000, 1000), (144000, 2000), (300000, 2500), (420000, 3000), (660000, 3500), (960000, 4500)]

def rules25 : List Rule := [
  { key := "tuitionPaid", who := .household, name := "教育专项附加扣除",
    statute := "个人所得税专项附加扣除暂行办法 (国发〔2018〕41号) 第五条、第八条; 国发〔2023〕13号 (子女教育每孩每月2 000元已在基准模型扣除; 本人学历继续教育每月400元)",
    taxable := fun h _ =>
      if num h "tuitionPaid" ≤ 0 then 0
      else if (arr h "children").isEmpty then 4800
      else if has h "cnChildDeduction" && !flag h "cnChildDeduction" then 24000 * (arr h "children").length
      else 0,
    acts := [.deduct] },
  { key := "employeeShareBenefit", who := .adult, name := "股权激励所得单独计税",
    statute := "财政部 税务总局公告2023年第25号 及 公告2024年第2号 (上市公司股权激励不并入综合所得，全额单独适用综合所得税率表，执行至2027年12月31日)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.scale "个人所得税 (股权激励)" cnBands 10000] },
  { key := "homeLoanInterest", who := .household, name := "住房贷款利息专项附加扣除",
    statute := "个人所得税法 第六条; 个人所得税专项附加扣除暂行办法 (国发〔2018〕41号) 第十四条 (首套住房贷款利息每年12 000元定额扣除)",
    taxable := fun h _ => if num h "homeLoanInterest" > 0 then 12000 else 0, acts := [.deduct] },
  { key := "childInvestmentIncome", who := .child, name := "子女投资所得 (本人按20%纳税)",
    statute := "个人所得税法 第一条、第二条、第三条(三)、第九条 (利息、股息、红利所得适用20%比例税率，以所得人为纳税人)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "dividends"] },
  { key := "childEarnings", who := .child, name := "子女工资薪金所得 (本人纳税)",
    statute := "个人所得税法 第一条、第二条、第六条、第九条",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
