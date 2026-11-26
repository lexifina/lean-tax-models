-- DOC
**Spain.** TRLIRNR (RDLeg. 5/2004) art. 24.1 and 25.1 a): a non-resident without a permanent establishment is
taxed on the gross employment income at 24 %, 19 % for residents of another EU or EEA state. LIRPF art. 95 bis: a
taxpayer resident for at least ten of the fifteen years before ceasing to be resident, holding shares worth more than
EUR 4,000,000 in total, or more than EUR 1,000,000 in an entity of which more than 25 % is held, includes the gain on
them at market value in the savings base of the last year of residence (art. 66, 76: 19 % to EUR 6,000, 21 % to
EUR 50,000, 23 % to EUR 200,000, 27 % to EUR 300,000, 30 % above).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "IRNR: rendimientos del trabajo (TRLIRNR art. 24, 25)", statute := "TRLIRNR art. 24.1 (gross income), art. 25.1 a) (24 %; 19 % for residents of the EU or EEA)",
    kind := .flat 2400, altBp := 1900, altStates := ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "SE", "IS", "NO", "LI"] }
def ex (_yr : String) : Exit :=
  { name := "Ganancias por cambio de residencia (LIRPF art. 95 bis)",
    statute := "LIRPF art. 95 bis (resident ten of the fifteen previous years; shares worth more than EUR 4,000,000, or more than EUR 1,000,000 with a stake above 25 %); savings scale art. 66, 76 (19-30 %)",
    kinds := [.listedShares, .unlistedShares], minYears := 10, minTotalValue := 4000000, orStakeBp := 2501, orValue := 1000000,
    kind := .bands [(0, 1900), (6000, 2100), (50000, 2300), (200000, 2700), (300000, 3000)] }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr), exit := some (ex _yr) }
