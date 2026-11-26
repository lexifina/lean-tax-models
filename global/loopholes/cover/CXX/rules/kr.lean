-- DOC
**Korea.** 조세특례제한법 제18조의2 (외국인근로자에 대한 과세특례): a foreign worker who begins work in Korea by 31 December
2026 may elect to be taxed at 19 % of the wage income instead of the scale, for 20 years from the start of work
(local income tax 10 % of it: 1.9 %).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "외국인근로자 단일세율 과세특례 (조특법 18조의2)",
        statute := "조세특례제한법 제18조의2 제2항: 19 % of the wage income (no deductions or credits), for 20 years from the start of work in Korea, on election; 지방세법 제103조의3: local income tax 10 % of the national tax",
        years := 20, arrivalTo := 2026, election := true, foreignersOnly := true, kind := .flat, flatBp := 2090,
        part := fun w _ => w }] }
