import NaGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

/-!
# Namibia 2026: youth internship allowance, Income Tax Act 1981 s. 17E (inserted by s. 2 of Act 4 of 2024)

Source: NamibLII consolidation at 2024-09-16 (held `R4/na/law/namiblii_ita_2024-09-16_wayback20260212.txt`):
"(2) In addition to actual costs deductions allowable in terms of this Act, where an intern and employer are parties to a
registered internship agreement during a year of assessment there shall ... be allowed to be deducted an internship
allowance from the income derived by such employer from the trade ... (3) The internship allowance ... shall be determined
in accordance with the following formula: (A/B) x C - C = Internship allowance in which formula- (a) “A” represents 50 per
cent of the amount represented by “C”; (b) “B” represents the corporate tax rate per cent; and (c) “C” represents the actual
cost incurred per annum or N$50 000, whichever is the lesser. (4) ... proportionate to the number of months ... (5) An
employer shall not claim an internship allowance for an internship period that exceeds 36 months of internship."

Reading. Taken literally (A = C / 2) the formula multiplies C by itself: one intern costing N$40 000 would give an
allowance of N$26.6 million, so a single intern would wipe out the tax of almost any employer. That is not the meaning of
an allowance capped by a N$50 000 cost. Read in context and for its purpose, "A" is the rate 50 per cent and "B" the
corporate rate per cent: (A/B) x C - C = C x (50 - B) / B, so that the ordinary deduction of the cost plus the allowance
saves the employer half the intern's cost (at 30 %: allowance 2/3 of C, deduction 5/3 of C, saving 50 % of C). The
Ministry of Finance has indicated this reading (A = 50 %; PwC Namibia, Tax First Alert and tax summary, 2025); no
corrected text is gazetted (Gazette lists read to No. 9067). The model applies this reading and says so on the line.
B by `company.sector`: 30 (Sch. 4 para. 3 (1) (a) (ii)), 37,5 mining, 55 diamond mining (above 50: no allowance).

Input (company): `naInterns` [{`cost` (N$ a year), `months` (in this year, default 12), `priorMonths` (internship months
already claimed, default 0)}]. Absent: every line unchanged.
-/

namespace NaGlobal.Y2026.Interns
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def interns (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«naInterns».arr (cj g)).toList

/-- "B": the company's rate per cent, in hundredths (3000 = 30). -/
def rateH (g : CanonGlobal) : Int :=
  let s := TaxKernel.K.«sector».str (cj g) ""
  if s == "diamondMining" then 5500 else if s == "mining" then 3750 else 3000

/-- s. 17E (3)-(5) for one intern, A read as 50 per cent: (50 / B) x C - C = C x (50 - B) / B, C at most N$50 000,
prorated by months, within 36 months. -/
def allowanceOf (bH : Int) (j : Lean.Json) : Int :=
  let c := min (pos (TaxKernel.K.«cost».int j)) 50000
  let months := min 12 (pos (TaxKernel.K.«months».int j 12))
  let allowed := min months (pos (36 - pos (TaxKernel.K.«priorMonths».int j)))
  let full := pos (divR .down (c * (5000 - bH)) bH)
  divR .down (full * allowed) 12

def allowance (g : CanonGlobal) : Int := (interns g).foldl (fun s j => s + allowanceOf (rateH g) j) 0

def note (a : Int) : String :=
  s!"; ITA s. 17E (Act 4 of 2024): internship allowance {a} = (A/B) x C - C with A read as 50 per cent and B the rate per cent (C at most N$50 000), so the cost deduction plus the allowance saves half the intern cost; the printed A = 50 per cent of C would square C, a reading the purpose excludes"

/-- The 2026 company family: the 2025 one on the company less the allowance. -/
def family : Family := Family.withFamilyId (
  { name := NaGlobal.corporate.name, covers := NaGlobal.corporate.covers,
    run := fun a g p =>
      let x := allowance g
      if x == 0 then NaGlobal.corporate.run a g p else
      let g' := { g with company := { g.company with exemptIncome := g.company.exemptIncome + x } }
      (NaGlobal.corporate.run a g' p).map fun ch =>
        if ch.tax == NaGlobal.citR.name then { ch with statute := ch.statute ++ note x } else ch }) NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies

private def i1 (cost : Int) (m : Int := 12) (pm : Int := 0) : Lean.Json :=
  Lean.Json.mkObj [("cost", Lean.toJson cost), ("months", Lean.toJson m), ("priorMonths", Lean.toJson pm)]

-- at 30 %: C 50 000 -> 33 333; C 40 000 -> 26 666; C 60 000 capped at 50 000; 6 months: half; 30 months before: 6 of 12
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3000 (i1 50000) == 33333
#guard allowanceOf 3000 (i1 40000) == 26666
#guard allowanceOf 3000 (i1 60000) == 33333
#guard allowanceOf 3000 (i1 40000 6) == 13333
#guard allowanceOf 3000 (i1 40000 12 30) == 13333
#guard allowanceOf 3000 (i1 40000 12 36) == 0
-- mining 37,5 %: C/3; diamond mining 55 %: none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3750 (i1 40000) == 13333
#guard allowanceOf 5500 (i1 40000) == 0

end NaGlobal.Y2026.Interns
