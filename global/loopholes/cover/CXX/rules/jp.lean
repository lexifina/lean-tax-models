-- DOC
**Japan.** 所得税法 164条2項2号, 169条, 170条 and 212条1項, 213条1項1号: a non-resident's domestic-source employment
income (161条1項12号イ) is taxed separately at 20 % without deductions; 復興特別所得税法 13条, 28条: 2.1 % of it (20.42 %);
no resident tax. 60条の2 (国外転出時課税): a resident for at least five of the ten years before departure who holds
securities worth ¥100 million or more is taxed as if they were sold at market value on departure; the gain is taxed
separately at 15 % (租税特別措置法 37条の10, 37条の11) plus 2.1 % (15.315 %).
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "非居住者の給与所得 (所得税法 212条, 213条)",
    statute := "所得税法 161条1項12号イ, 164条2項2号, 169条, 170条, 212条1項, 213条1項1号 (20 %, no deductions); 復興特別所得税法 13条, 28条 (2.1 %): 20.42 %",
    kind := .flat 2042 }
def ex (_yr : String) : Exit :=
  { name := "国外転出時課税 (所得税法 60条の2)",
    statute := "所得税法 60条の2 (resident five of the ten years before; securities of ¥100 million or more; deemed sale at market value); 租税特別措置法 37条の10, 37条の11 (15 %); 復興特別所得税 2.1 %",
    kinds := [.listedShares, .unlistedShares, .bonds], minYears := 5, minTotalValue := 99999999, kind := .flat 1532 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr), exit := some (ex _yr) }
