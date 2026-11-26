-- DOC
**Italy.** D.Lgs. 27 dicembre 2023, n. 209, art. 5 (workers transferring residence from 2024): employment income
contributes to the taxable income at 50 % (40 % with a minor child, comma 2), within EUR 600,000 a year, in the tax
period of transfer and the four following, if not resident in Italy in the three previous tax periods (six or seven
after work for the same group: not modelled; the high qualification and the four-year stay are taken as met).
D.Lgs. 14 settembre 2015, n. 147, art. 16 (transfers 2020-2023): employment income contributes at 30 % for five tax
periods, if not resident in the two previous periods.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Regime agevolato per i lavoratori impatriati (D.Lgs. 209/2023 art. 5)",
        statute := "D.Lgs. 27 dicembre 2023, n. 209, art. 5, commi 1-2: 50 % of employment income within EUR 600,000 exempt (60 % with a minor child), tax period of transfer and the four following; not resident in the three previous tax periods",
        years := 5, minAbsent := 3, arrivalFrom := 2024,
        part := fun w child => mulBp (min w 600000) (if child then 6000 else 5000) },
      { name := "Regime speciale per lavoratori impatriati (D.Lgs. 147/2015 art. 16)",
        statute := "D.Lgs. 14 settembre 2015, n. 147, art. 16, comma 1 (as amended by D.L. 34/2019): employment income contributes at 30 % for five tax periods; not resident in the two previous periods",
        years := 5, minAbsent := 2, arrivalFrom := 2020, arrivalTo := 2023,
        part := fun w _ => mulBp w 7000 }] }
