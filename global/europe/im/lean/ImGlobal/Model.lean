import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Isle of Man: personal income tax (the 1.x line) and company income tax, 2025 and 2026 (written by WA, cover)

Income Tax Act 1970 (as amended; Treasury practice notes PN 225/25 and PN 227/26): personal allowance GBP 14,750
for 2025-26 and GBP 17,000 for 2026-27, reduced by GBP 1 for every GBP 2 of income above GBP 100,000; 10 % on the first
GBP 6,500 of taxable income and 21 % above; the tax cap (GBP 220,000) applies only on election (`taxCapElection`).
Companies: 0 % standard rate; 10 % banking business and large retail; 20 % income from land and property in the Island.
No capital gains tax. The tax years 2025-26 and 2026-27 are the model's 2025 and 2026.
-/

namespace ImGlobal
open TaxKernel TaxKernel.Global Lean

def bp (x r : Int) : Int := divR .down (x * r) BP

/-- Income of an adult: own earnings and pension, and a share of the household's interest, dividends and rent (equal
halves for two adults). Capital gains are not income: there is no capital gains tax. -/
def incomeOf (c : Canon) (i : Nat) (a : Adult) : Int :=
  let sh (x : Int) : Int := if c.adults.length == 2 then (if i == 0 then half1 x else half2 x) else x
  pos (a.wages + a.selfEmployment + a.pension + sh c.interest + sh c.dividends + sh c.rentalIncome)

def allowance (y : Nat) (x : Int) : Int := pos ((if y ≥ 2026 then 17000 else 14750) - divR .down (pos (x - 100000)) 2)

def unitTax (y : Nat) (cap : Bool) (x : Int) : Int :=
  let t := bp (min 6500 (pos (x - allowance y x))) 1000 + bp (pos (x - allowance y x - 6500)) 2100
  if cap then min 220000 t else t

def taxOf (y : Nat) (c : Canon) : Int :=
  let cap := (c.bool? "taxCapElection").getD false
  isum (c.adults.zipIdx.map fun (a, i) => unitTax y cap (incomeOf c i a))

def out (y : Nat) (c : Canon) : Out :=
  let t := taxOf y c
  Out.make c "IM" "GBP" t (detail := [Out.d "taxYear" (y : Int), Out.d "income" (isum ((c.adults.zipIdx.map fun (a, i) => incomeOf c i a)))])
    (unsupported := ["social security contributions not modelled (grade C)", "capital gains: no capital gains tax (not income)"]
      ++ (if c.children.isEmpty then [] else ["child and other personal reliefs not modelled"]))

def country : Country := { code := "IM", name := "Isle of Man", currency := "GBP", year := "2025", compute := out 2025 }
def country26 : Country := { code := "IM", name := "Isle of Man", currency := "GBP", year := "2026", compute := out 2026 }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain country args

/-! ## Company income tax -/

/-- Company rate from the company's activity flags. -/
def citRate (co : Company) : Int :=
  if co.flags.contains "largeRetailer" || co.flags.contains "financialServices" then 1000 else 0

def wht : Wht := { name := "Withholding tax", rules := Wht.zeroOn [.dividend, .interest] "Income Tax Act 1970: no tax withheld on dividends or interest paid to non-residents" }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF (y : Nat) : Family :=
  { name := "1200 company income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let land := pos (TaxKernel.K.«propertyIncome».int (g.raw.getObjValD TaxKernel.K.«company».name))
      let rest := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome - land)
      [charge .cit "Income tax (companies)" (rest + land) id (fun _ => bp rest (citRate g.company) + bp land 2000)
        (statute := "Income Tax Act 1970 as amended by the Income Tax (Corporate Taxpayers) Act 2006: 0 % standard rate, 10 % banking business and large retail, 20 % income from Isle of Man land and property" ++ s!" (tax year {y})")] ++ wht.charges g.company }

def base : GlobalModel := GlobalModel.ofCountry country

def model : GlobalModel :=
  { base with
    families := [citF 2025],
    notes := ["Isle of Man: no capital gains tax; company rate 0 % unless the company's flags or propertyIncome bring it in the 10 % or 20 % bands"],
    unsupported := fun _ g => if g.entity == .company && (g.company.flags.isEmpty) then [] else [] }

def plan : YearPlan :=
  { year := 2026, pit := .line (fun args c => (country26.computeWith args c).toJson) "Treasury PN 227/26 (Budget 2026): personal allowance GBP 17,000, 10 % on the first GBP 6,500, 21 % above, cap GBP 220,000 on election; company rates unchanged",
    families := fun n => if n == "1200 company income tax" then .replace [citF 2026] else .unknown,
    notes := ["Isle of Man 2026: Treasury PN 227/26 (Budget 2026): personal allowance GBP 17,000, 10 % on the first GBP 6,500, 21 % above, cap GBP 220,000 on election; company rates unchanged"] }

def model26 : GlobalModel := model.forYear plan

def dated : DatedModel := { base := model, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard unitTax 2025 false 30000 == 650 + 1837
#guard unitTax 2026 false 30000 == 650 + 1365
#guard allowance 2025 129500 == 0
#guard unitTax 2025 true 5000000 == 220000

end ImGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ImGlobal.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ImGlobal.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ImGlobal.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
