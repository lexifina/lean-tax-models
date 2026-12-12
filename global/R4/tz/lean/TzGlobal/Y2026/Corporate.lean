import TzGlobal.Model
import TaxKernel.WellFormed

/-! # Tanzania 2026: corporate income tax and withholding on non-residents (1200). Builder 3, eighth session.

Finance Act 2026 (No. 2 of 2026) Part IX (ss. 20-27) amends the Income Tax Act Cap. 332 ss. 10, 33A, 44, 116, 116A, 118
and First Schedule paras 2 (presumptive) and 4; para 3 (30 %; the perpetual-loss minimum) is untouched (research F, A).
The minimum is 1 % of turnover from 1 July 2025 (FA 2025 s. 60 (d) (ii)), so for the calendar year of income 2026 it is
1 % on the whole year (the 2025 model apportions 181/365 at 0.5 % and 184/365 at 1 %).
Withholding on non-residents (para 4): dividends 10 %, interest 10 % (para 4 (b) (i)-(ii)) and services 15 % (para 4 (c)
(i)) unchanged; FA 2026 s. 27 deletes para 4 (b) (iii) (10 % on one kind of royalty) and adds para 4 (c) (d), 1 % on
payments under s. 109A, from 1 July 2026. The model's royalties are at the para 4 (b) (iv) 15 % as in 2025 (research F
reads the residual rate as an interpretation: B); s. 109A payments are no input (listed). -/

namespace TzGlobal.Y2026
open TaxKernel TaxKernel.Global

def amt2026 (turnover : Int) : Int := max turnover 0 / 100

def amtOf26 (co : Company) : R4.MinTax := if co.flags.contains "perpetualLoss3" then { fixed := amt2026 co.turnover } else {}

def citStatute26 : String :=
  "ITA Cap. 332 First Schedule para 3 (1) (30 %); para 3 (3) perpetual-loss minimum 1 % of turnover (from 1.7.2025, FA 2025 s. 60 (d) (ii)) on the whole calendar year of income 2026; para 3 untouched by Finance Act 2026 Part IX (read; research F, A)"

def wht26 : Wht :=
  { TzGlobal.wht with
    rules := TzGlobal.wht.rules.map fun r =>
      { r with statute := r.statute ++ "; 2026: Finance Act 2026 s. 27 leaves para 4 (b) (i)-(ii), (iv) and (c) (i); para 4 (b) (iii) deleted, royalties at para 4 (b) (iv) as in 2025 (research F, B)" } }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

def corporateFamilies26 : List Family :=
  [{ TzGlobal.corporate with
     run := fun _ g _ =>
       if g.entity != .company then [] else
       [R4.citCharge TzGlobal.cit (amtOf26 g.company) g.company citStatute26] ++ wht26.charges g.company }]

def corporateNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["ITA First Schedule para 4 (c) (d) (Finance Act 2026 s. 27, from 1.7.2026): 1 % withholding on payments under s. 109A: not modelled (no input)"]
  ++ (if g.company.profit < 0 then ["ITA First Schedule para 3 (3): the 1 % turnover minimum only after three consecutive years of perpetual unrelieved loss (flag perpetualLoss3)"] else [])

-- 30 % unchanged; the minimum at 1 % on the whole of 2026 (2025: 7 520 on 1 000 000 by the day split)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax TzGlobal.cit (amtOf26 {}) { profit := 1000000 } == 300000
#guard amt2026 1000000 == 10000
#guard TzGlobal.amt2025 1000000 == 7520
#guard (let co : Company := { profit := -5, turnover := 1000000, flags := ["perpetualLoss3"] }; R4.corpTax TzGlobal.cit (amtOf26 co) co) == 10000
#guard (let co : Company := { profit := -5, turnover := 1000000, flags := ["perpetualLoss3"] }; R4.corpTax TzGlobal.cit (TzGlobal.amtOf co) co) == 7520
-- a profitable company with the flag: the larger of 30 % and the minimum (2025: 75 205)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let co : Company := { profit := 100000, turnover := 10000000, flags := ["perpetualLoss3"] }; R4.corpTax TzGlobal.cit (amtOf26 co) co) == 100000
#guard wht26.amount { kind := .dividend, amount := 1000000 } == 100000
#guard wht26.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht26.amount { kind := .services, amount := 1000000 } == 150000

end TzGlobal.Y2026
