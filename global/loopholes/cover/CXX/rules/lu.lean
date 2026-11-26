-- DOC
**Luxembourg.** LIR art. 115, n° 13b (from tax year 2025): 50 % of the gross annual remuneration paid to an impatriate is
exempt, on remuneration of at most EUR 400,000, when the fixed remuneration is at least EUR 75,000 and the person was
neither resident nor living within 150 km of the border in the five tax years before taking up the post, until the end
of the eighth tax year after it (the employer lists the employee).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Exemption des impatriés (L.I.R. art. 115, n° 13b)",
        statute := "L.I.R. art. 115, n° 13b: 50 % of the gross remuneration (at most EUR 400,000) exempt; fixed remuneration at least EUR 75,000; not resident in the five previous tax years; until the end of the eighth tax year after taking up the post",
        years := 9, minAbsent := 5, minWages := 75000, part := fun w _ => mulBp (min w 400000) 5000 }] }
