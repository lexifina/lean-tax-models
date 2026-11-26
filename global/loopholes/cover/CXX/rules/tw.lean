-- DOC
**TW.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
**Taiwan.** Income Tax Act art. 2 (2), 73 and 88 with the Standards for Withholding Rates art. 3 (1): salaries of a non-resident (in Taiwan less than 183 days in the year) are taxed by withholding at 18 % (6 % when not above 1.5 times the minimum wage: not modelled).
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Non-resident salaries (Income Tax Act art. 73, 88)", statute := "Income Tax Act art. 2 (2), art. 73, art. 88; Standards for Withholding Rates art. 3 (1): 18 %",
    kind := .flat 1800 }
def rules (_yr : String) : Rules :=
  { acq := [],
    nonResident := some (nr _yr) }
