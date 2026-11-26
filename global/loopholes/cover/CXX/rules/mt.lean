-- DOC
**Malta.** Income Tax Act (Cap. 123) art. 56 (1) (c): individuals not resident in Malta are taxed at 0 % to EUR 700, 20 % to EUR 3,100, 30 % to EUR 7,800 and 35 % above.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Non-resident rates (ITA Cap. 123 art. 56 (1) (c))", statute := "Income Tax Act (Cap. 123) art. 56 (1) (c): 0 % to EUR 700, 20 % to EUR 3,100, 30 % to EUR 7,800, 35 % above",
    kind := .bands [(0, 0), (700, 2000), (3100, 3000), (7800, 3500)] }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr) }
