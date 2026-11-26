-- DOC
**Peru.** Ley del Impuesto a la Renta art. 54 (e) and art. 76: employment income of a non-domiciled individual is taxed at 30 % without deductions.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Rentas del trabajo de no domiciliados (LIR art. 54)", statute := "Ley del Impuesto a la Renta (TUO DS 179-2004-EF) art. 54 inciso g), art. 76: 30 %",
    kind := .flat 3000 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr) }
