-- DOC
**Cyprus.** Income Tax Law 118(I)/2002 art. 8: (23A) 50 % of the remuneration from a first employment in the Republic
from 1 January 2022, if not resident for at least 15 consecutive years before it, in each year the remuneration
exceeds EUR 55,000, for 17 tax years from the year of first employment; (23) for employment begun before the 2022
amendment: 50 % for 10 years when it exceeds EUR 100,000, not for a person resident in three of the five previous
years; (21A) 20 % of the remuneration or EUR 8,550, whichever is lower, for a first employment from the 2022 amendment
to 2027 after three years employed abroad, for seven tax years from the year after it began; (21) the same for
employment begun in 2012-2022, for five years from the following year.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Exemption of 50 % of remuneration (ITL art. 8 (23A))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (23A): 50 %, first employment from 1 January 2022, not resident 15 consecutive years before, remuneration above EUR 55,000, 17 tax years",
        years := 17, minAbsent := 15, arrivalFrom := 2022, minWages := 55001, part := fun w _ => mulBp w 5000 },
      { name := "Exemption of 50 % of remuneration (ITL art. 8 (23))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (23): 50 % for 10 years when the remuneration exceeds EUR 100,000; not resident in three of the five previous years",
        years := 10, minAbsent := 3, arrivalTo := 2021, minWages := 100001, part := fun w _ => mulBp w 5000 },
      { name := "Exemption of 20 % of remuneration (ITL art. 8 (21A))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (21A): 20 % or EUR 8,550, whichever is lower, seven tax years from the year after a first employment begun from the 2022 amendment to 2027, after three years employed abroad",
        firstYear := 1, years := 8, minAbsent := 3, arrivalFrom := 2022, arrivalTo := 2027, part := fun w _ => min (mulBp w 2000) 8550 },
      { name := "Exemption of 20 % of remuneration (ITL art. 8 (21))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (21): 20 % or EUR 8,550, whichever is lower, five years from the year after an employment begun 2012-2022 by a person resident abroad before it",
        firstYear := 1, years := 6, minAbsent := 1, arrivalFrom := 2012, arrivalTo := 2021, part := fun w _ => min (mulBp w 2000) 8550 }] }
