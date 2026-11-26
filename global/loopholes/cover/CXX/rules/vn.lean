-- DOC
**Viet Nam.** Law on Personal Income Tax (04/2007/QH12, as amended) Article 25: the employment income of a non-resident individual is taxed at 20 % of the taxable income, without deductions.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Non-resident employment income (PIT Law art. 26)", statute := "Law on Personal Income Tax 04/2007/QH12 (as amended) Article 26 (1): 20 %",
    kind := .flat 2000 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr) }
