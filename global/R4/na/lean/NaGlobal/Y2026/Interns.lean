import NaGlobal.Model

/-!
# Namibia 2026: youth internship allowance, Income Tax Act 1981 s. 17E (inserted by s. 2 of Act 4 of 2024)

Source: NamibLII consolidation at 2024-09-16:
"(2) In addition to actual costs deductions allowable in terms of this Act, where an intern and employer are parties to a
registered internship agreement during a year of assessment there shall ... be allowed to be deducted an internship
allowance from the income derived by such employer from the trade ... (3) The internship allowance ... shall be determined
in accordance with the following formula: (A/B) x C - C = Internship allowance in which formula- (a) “A” represents 50 per
cent of the amount represented by “C”; (b) “B” represents the corporate tax rate per cent; and (c) “C” represents the actual
cost incurred per annum or N$50 000, whichever is the lesser. (4) ... proportionate to the number of months ... (5) An
employer shall not claim an internship allowance for an internship period that exceeds 36 months of internship."

As written the formula multiplies C by itself: with B the rate per cent (30 for a company, Sch. 4 para. 3 (1) (a) (ii);
37,5 mining, 55 diamond mining by `company.sector`), an intern costing N$50 000 gives (25 000 / 30) x 50 000 - 50 000 =
N$41 616 667. The model applies the text as written (the intended reading is not in the text) and says so on the line.

Input (company): `naInterns` [{`cost` (N$ a year), `months` (in this year, default 12), `priorMonths` (internship months
already claimed, default 0)}]. Absent: every line unchanged.
-/

namespace NaGlobal.Y2026.Interns
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? "company" with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def interns (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (arrField (cj g) "naInterns").toList

/-- "B": the company's rate per cent, in hundredths (3000 = 30). -/
def rateH (g : CanonGlobal) : Int :=
  let s := strField (cj g) "sector" ""
  if s == "diamondMining" then 5500 else if s == "mining" then 3750 else 3000

/-- s. 17E (3)-(5) for one intern, as written: (A / B) x C - C with A = C / 2, prorated by months, within 36 months. -/
def allowanceOf (bH : Int) (j : Lean.Json) : Int :=
  let c := min (pos (intField j "cost")) 50000
  let months := min 12 (pos (intField j "months" 12))
  let allowed := min months (pos (36 - pos (intField j "priorMonths")))
  let full := pos (divR .down (50 * c * c) bH - c)
  divR .down (full * allowed) 12

def allowance (g : CanonGlobal) : Int := (interns g).foldl (fun s j => s + allowanceOf (rateH g) j) 0

def note (a : Int) : String :=
  s!"; ITA s. 17E (Act 4 of 2024): internship allowance {a} by the formula as written, (A/B) x C - C with A = C/2 and B the rate per cent (the formula squares C)"

/-- The 2026 company family: the 2025 one on the company less the allowance. -/
def family : Family :=
  { name := NaGlobal.corporate.name, covers := NaGlobal.corporate.covers,
    run := fun a g p =>
      let x := allowance g
      if x == 0 then NaGlobal.corporate.run a g p else
      let g' := { g with company := { g.company with exemptIncome := g.company.exemptIncome + x } }
      (NaGlobal.corporate.run a g' p).map fun ch =>
        if ch.tax == NaGlobal.citR.name then { ch with statute := ch.statute ++ note x } else ch }

private def i1 (cost : Int) (m : Int := 12) (pm : Int := 0) : Lean.Json :=
  Lean.Json.mkObj [("cost", Lean.toJson cost), ("months", Lean.toJson m), ("priorMonths", Lean.toJson pm)]

-- C 50 000: 50 x 50 000² / 3000 - 50 000 = 41 616 666; C 40 000: 26 626 666; 6 months: half; 30 months before: 6 of 12
#guard allowanceOf 3000 (i1 50000) == 41616666
#guard allowanceOf 3000 (i1 40000) == 26626666
#guard allowanceOf 3000 (i1 40000 6) == 13313333
#guard allowanceOf 3000 (i1 40000 12 30) == 13313333
#guard allowanceOf 3000 (i1 40000 12 36) == 0

end NaGlobal.Y2026.Interns
