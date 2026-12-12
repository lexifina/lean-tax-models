import BhGlobal.Payroll

/-!
# Bahrain 2026: LMRA fees (3000); builder 6 (errata reviewer M3 bh 3)

Prime Minister's Decision No. 79 of 2025 (29.12.2025; LLOC `RCAB7925`, `law/bh_RCAB7925.txt`) replaces art. 1 of
Decision 26/2008 from 1 January 2026 (art. 3). Its 2026 column: a monthly fee of **BHD 7.5** for each of the employer's
first five foreign workers and **BHD 12.5** for each further one (2025: 5 and 10), and an **annual** issue/renewal fee of
**BHD 105** per work permit, "collected in proportion to the permit term" (2025: BHD 200 per permit, not booked). The
steps of 1.1.2027, 2028 and 2029 are outside the 2026 key. Model: 12 × the monthly fees, and BHD 105 for each foreign
worker (a full year of permit assumed).
-/

namespace BhGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

/-- Decision 79/2025, 2026 column: the year's monthly fees for `n` foreign workers (12 × 7.5 = 90, 12 × 12.5 = 150). -/
def lmraYear26 (n : Int) : Int := 90 * min (pos n) 5 + 150 * pos (n - 5)

def lmraStatute26 : String :=
  "LMR Law 19/2006 art. 4, 42; PM Decision 26/2008 art. 1 as replaced by Decision 79/2025 (from 1.1.2026): BHD 7.5 a month for each of the first five foreign workers, 12.5 for each further one"

def permitStatute26 : String :=
  "PM Decision 26/2008 art. 1 as replaced by Decision 79/2025 (from 1.1.2026): annual issue or renewal fee BHD 105 per work permit, collected in proportion to the permit term (a full year for each foreign worker)"

def payroll26 : Family :=
  { BhGlobal.payroll with
    run := fun _ g _ =>
      let e := bhCoInt g "expatWorkers"
      if g.entity != .company || e < 0 then [] else
      [charge .payroll "الرسم الشهري عن كل عامل أجنبي (هيئة تنظيم سوق العمل)" e pos lmraYear26 (statute := lmraStatute26),
       charge .payroll "الرسم السنوي للإصدار أو التجديد (تصريح العمل)" e pos (fun n => 105 * n) (statute := permitStatute26)] }

def payrollUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company then
    (if bhCoInt g "expatWorkers" < 0 then
      ["3000 LMRA fees 2026 (BHD 7.5 a month for each of the first five foreign workers, 12.5 for each further one; BHD 105 a year per work permit): company.expatWorkers not given (grade C)"]
    else ["3000 LMRA annual permit fee: a full year of permit assumed for each foreign worker (Decision 79/2025 prorates it to the permit term)"])
  else []

-- the five-worker boundary on both sides, both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lmraYear26 5 == 450 && 12 * BhGlobal.lmraMonthly 5 == 300
#guard lmraYear26 6 == 600 && 12 * BhGlobal.lmraMonthly 6 == 420
#guard lmraYear26 3 == 270 && lmraYear26 12 == 1500

def coCase (n : Nat) : CanonGlobal :=
  { id := "t", entity := .company, household := { id := "t" },
    raw := (Lean.Json.parse ("{\"company\": {\"expatWorkers\": " ++ toString n ++ "}}")).toOption.getD Lean.Json.null }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (payroll26.run [] (coCase 12) []).map (·.due) == [1500, 1260]
#guard (BhGlobal.payroll.run [] (coCase 12) []).map (·.due) == [1140]

end BhGlobal.Y2026
