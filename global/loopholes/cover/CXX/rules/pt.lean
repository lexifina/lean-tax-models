-- DOC
**Portugal.** Estatuto dos Benefícios Fiscais art. 58.º-A (incentivo fiscal à investigação científica e inovação, from
2024): employment income from qualifying activities is taxed at the special rate of 20 % for ten years, for persons not
resident in Portugal in the five previous years, on registration; CIRS art. 16.º (8)-(12) and 72.º (10) (non-habitual
residents, arrivals to 2023): 20 % on income from high value-added activities for ten years, same prior condition.
CIRS art. 71.º, n.º 4, a): employment income of non-residents is taxed at the final rate of 25 %.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules. Decreto-Lei n.º 442-A/88, art. 5.º: gains on assets acquired before the CIRS took effect (1 January 1989) are not
subject to IRS.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Não residentes: rendimentos do trabalho (CIRS art. 71.º, n.º 4)", statute := "CIRS art. 71.º, n.º 4, a): 25 % final withholding on employment income of non-residents",
    kind := .flat 2500 }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "IFICI (EBF art. 58.º-A)",
        statute := "Estatuto dos Benefícios Fiscais art. 58.º-A: employment income from qualifying activities at 20 % for ten years; not resident in the five previous years; registration",
        years := 10, minAbsent := 5, arrivalFrom := 2024, election := true, kind := .flat, flatBp := 2000, part := fun w _ => w },
      { name := "Residente não habitual (CIRS art. 16.º, 72.º (10))",
        statute := "CIRS art. 16.º (8)-(12), art. 72.º (10): income from high value-added activities at 20 % for ten years; not resident in the five previous years; registration",
        years := 10, minAbsent := 5, arrivalTo := 2023, election := true, kind := .flat, flatBp := 2000, part := fun w _ => w }],
    nonResident := some (nr _yr),
    acq := [
      { name := "Bens adquiridos antes de 1989", statute := "Decreto-Lei n.º 442-A/88, art. 5.º (gains on assets acquired before 1 January 1989 not subject to IRS)",
        kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], before := "1989-01-01" }] }
