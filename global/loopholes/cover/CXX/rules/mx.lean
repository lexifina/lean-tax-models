-- DOC
**MX.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
**Mexico.** LISR art. 154: wages of a non-resident from a source in Mexico are exempt up to MXN 125,900 in 12 months, taxed at 15 % up to MXN 1,000,000 and at 30 % above.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Salarios de residentes en el extranjero (LISR art. 154)", statute := "Ley del Impuesto sobre la Renta art. 154 (exempt to MXN 125,900; 15 % to MXN 1,000,000; 30 % above)",
    kind := .bands [(0, 0), (125900, 1500), (1000000, 3000)] }
def rules (_yr : String) : Rules :=
  { acq := [],
    nonResident := some (nr _yr) }
