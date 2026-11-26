-- DOC
**Brazil.** Lei 9.779/1999 art. 7: income from work paid to a resident abroad is subject to 25 % withholding at source.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "IRRF sobre rendimentos do trabalho de residente no exterior (Lei 9.779/1999 art. 7)", statute := "Lei 9.779/1999 art. 7 (25 %)",
    kind := .flat 2500 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr) }
