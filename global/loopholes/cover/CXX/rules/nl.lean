-- DOC
**Netherlands.** Wet op de loonbelasting 1964 art. 31a lid 2 sub e and Uitvoeringsbesluit loonbelasting 1965 art.
10e-10ec (30 %-regeling): for an employee recruited from abroad (living more than 150 km from the Dutch border in 16 of
the 24 months before; modelled as two years of non-residence), the employer may pay 30 % of the wage free of tax for at
most 60 months, on a joint request; the taxable wage must exceed the salary norm (2025: EUR 46,660; 2026: EUR 48,013,
not read from an official text), and the 30 % is taken of at most the WNT maximum (2025: EUR 246,000; 2026: EUR
262,000, not read from an official text).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def norm (yr : String) : Int := if yr == "2026" then 48013 else 46660
def wnt (yr : String) : Int := if yr == "2026" then 262000 else 246000
def rules (yr : String) : Rules :=
  { inbound := [
      { name := "30 %-regeling (Uitvoeringsbesluit LB 1965 art. 10e)",
        statute := s!"Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec: 30 % of the wage (of at most EUR {wnt yr}) free for 60 months; taxable wage above EUR {norm yr}; recruited from abroad; joint request",
        years := 5, minAbsent := 2, election := true, minWages := norm yr * 10 / 7,
        part := fun w _ => mulBp (min w (wnt yr)) 3000 }] }
