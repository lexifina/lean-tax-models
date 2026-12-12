import BwGlobal.Corporate
import TaxKernel.Global2.MultiYear
import TaxKernel.WellFormed

/-! # Botswana 2026: company tax and withholding on payments to non-residents (1200)

Research bw.json entries 7 and 8 (reviewer D, A; RESEARCH_ERRATA 2026-11-22 bw 7):
* Company tax: Income Tax Act, 2026 Sched. 1 para 3 (d) sets 24.5 % for tax years from 2026/27 (1.7.2026 - 30.6.2027);
  s. 144 (a) keeps Cap. 52:01 (22 %) for earlier tax years, and s. 45 (7) gives an accounting period the law of the tax
  year ending inside it. Key 2026 is a calendar-2026 accounting period, in which tax year 2025/26 ends (30.6.2026): 22 %.
* Non-resident withholding is by payment date: Income Tax Act, 2026 Sched. 1 para 6 cuts dividends to 10 % from
  1.7.2026 (interest, royalties, technical/management fees stay 15 %). A line dated before 2026-07-01 keeps the 2025
  rules; a line from that date, or undated (the kernel's default event date is 1 July), takes para 6. Builder 3. -/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global

def whtR26 : Wht :=
  { name := "Withholding tax on payments to non-residents (s. 58, Seventh Schedule)",
    rules := [{ kind := .services, rateBp := 1500, statute := "Income Tax Act, 2026 Sched. 1 para 6: technical and management fees to non-residents 15 % (from 2026-07-01)" },
              { kind := .royalty, rateBp := 1500, statute := "Income Tax Act, 2026 Sched. 1 para 6: royalties to non-residents 15 % (from 2026-07-01)" },
              { kind := .interest, rateBp := 1500, statute := "Income Tax Act, 2026 Sched. 1 para 6: interest to non-residents 15 % (from 2026-07-01)" },
              { kind := .dividend, rateBp := 1000, statute := "Income Tax Act, 2026 Sched. 1 para 6: dividends to non-residents 10 % (from 2026-07-01; 15 % before)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR26_valid : TaxKernel.Global.Wht.wf whtR26 = true := by decide

def citStatute26 : String :=
  "Income Tax Act Cap. 52:01 (rate as stated by BURS 'Companies', an archived copy 19 Apr 2025): resident companies 22 %; 2026: Income Tax Act, 2026 ss. 45 (7), 144 (a): a calendar-2026 accounting period takes the law of tax year 2025/26 (Cap. 52:01, 22 %); 24.5 % (Sched. 1 para 3 (d)) from tax year 2026/27"

def corporate26 : Family :=
  { BwGlobal.corporate with
    run := fun _ g _ => if g.entity != .company then [] else
      [R4.citCharge citR minT g.company citStatute26 (step := 1)] ++
      (if eventDate g < "2026-07-01" then whtR.charges g.company else whtR26.charges g.company) }

def corporateFamilies26 : List Family := [corporate26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR26.amount { kind := .dividend, amount := 1000000 } == 100000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .services, amount := 1000000 } == 150000
/- company tax on 1 000 000 profit stays 22 % for a calendar-2026 period -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 220000

end BwGlobal.Y2026
