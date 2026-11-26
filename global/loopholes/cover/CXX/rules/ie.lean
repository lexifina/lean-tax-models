-- DOC
**Ireland.** TCA 1997 s. 825C (Special Assignee Relief Programme): 30 % of the employment income between EUR 100,000 and
EUR 1,000,000 is relieved for five consecutive tax years, for a relevant employee not resident in the State in the
five tax years before arriving in 2023-2025 (Finance Act 2022 s. 8), certified by the employer. Finance Act 2025 extends it to arrivals in 2026-2030 with EUR 125,000 as the lower threshold and the minimum base salary (Revenue Tax and Duty Manual Part 34-00-10). The relief is from income tax only: the income disregarded stays within the charge to USC and PRSI (TDM 34-00-10), so only the 1.x `incomeTax` line is recomputed.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Special Assignee Relief Programme (TCA s. 825C)",
        statute := "TCA 1997 s. 825C: 30 % of employment income between EUR 100,000 and EUR 1,000,000 relieved for five tax years; not resident in the five previous tax years; arrivals to 2025; employer certificate; relief from income tax only, USC and PRSI charged on the full income (TDM 34-00-10)",
        years := 5, minAbsent := 5, arrivalTo := 2025, minWages := 100000, election := true, taxes := ["incomeTax"],
        part := fun w _ => mulBp (max 0 (min w 1000000 - 100000)) 3000 },
      { name := "Special Assignee Relief Programme (TCA s. 825C), arrivals 2026-2030",
        statute := "TCA 1997 s. 825C as amended by Finance Act 2025: 30 % of employment income between EUR 125,000 and EUR 1,000,000 relieved for five tax years; base salary at least EUR 125,000; not resident in the five previous tax years; arrivals 2026 to 2030; employer certificate; relief from income tax only, USC and PRSI charged on the full income (Revenue Tax and Duty Manual Part 34-00-10)",
        years := 5, minAbsent := 5, arrivalFrom := 2026, arrivalTo := 2030, minWages := 125000, election := true, taxes := ["incomeTax"],
        part := fun w _ => mulBp (max 0 (min w 1000000 - 125000)) 3000 }] }
