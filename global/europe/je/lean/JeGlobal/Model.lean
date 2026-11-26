import TaxKernel.Global2

/-! # Jersey: personal income tax (the 1.x line) and company income tax, 2025 and 2026 (written by WA, cover)

Income Tax (Jersey) Law 1961: individuals pay the lower of the standard rate (20 % of income) and the marginal
rate (26 % of income above the exemption threshold). Thresholds (gov.je, 2025 and 2026 tax allowances): 2025 single
GBP 20,700, married or civil partners assessed jointly GBP 33,200; 2026 single GBP 21,250, every taxpayer assessed
independently. Companies (Part 9A): 0 % general rate; 10 % financial services companies; 20 % utility companies, large
corporate retailers and income from Jersey land and property. No capital gains tax.
-/

namespace JeGlobal
open TaxKernel TaxKernel.Global Lean

def bp (x r : Int) : Int := divR .down (x * r) BP

/-- Income of an adult: own earnings and pension, and a share of the household's interest, dividends and rent (equal
halves for two adults). Capital gains are not income: there is no capital gains tax. -/
def incomeOf (c : Canon) (i : Nat) (a : Adult) : Int :=
  let sh (x : Int) : Int := if c.adults.length == 2 then (if i == 0 then half1 x else half2 x) else x
  pos (a.wages + a.selfEmployment + a.pension + sh c.interest + sh c.dividends + sh c.rentalIncome)

def threshold (y : Nat) (joint : Bool) : Int :=
  if y ≥ 2026 then 21250 else if joint then 33200 else 20700

/-- Lower of 20 % of income and 26 % of the income above the exemption threshold. -/
def unitTax (y : Nat) (joint : Bool) (x : Int) : Int := min (bp x 2000) (bp (pos (x - threshold y joint)) 2600)

def taxOf (y : Nat) (c : Canon) : Int :=
  let xs := c.adults.zipIdx.map fun (a, i) => incomeOf c i a
  if y < 2026 && c.married && c.adults.length == 2 then unitTax y true (isum xs) else isum (xs.map (unitTax y false))

def out (y : Nat) (c : Canon) : Out :=
  let t := taxOf y c
  Out.make c "JE" "GBP" t (detail := [Out.d "taxYear" (y : Int), Out.d "income" (isum ((c.adults.zipIdx.map fun (a, i) => incomeOf c i a)))])
    (unsupported := ["social security contributions not modelled (incomplete)", "capital gains: no capital gains tax (not income)"]
      ++ (if c.children.isEmpty then [] else ["child and other personal reliefs not modelled"]))

def country : Country := { code := "JE", name := "Jersey", currency := "GBP", year := "2025", compute := out 2025 }
def country26 : Country := { code := "JE", name := "Jersey", currency := "GBP", year := "2026", compute := out 2026 }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain country args

/-! ## Company income tax -/

/-- Company rate from the company's activity flags. -/
def citRate (co : Company) : Int :=
  if co.flags.contains "utility" || co.flags.contains "largeRetailer" then 2000
  else if co.flags.contains "financialServices" then 1000 else 0

def wht : Wht := { name := "Withholding tax", rules := Wht.zeroOn [.dividend, .interest] "Income Tax (Jersey) Law 1961: no tax withheld on dividends or interest paid to non-residents" }

def citF (y : Nat) : Family :=
  { name := "1200 company income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let land := pos (intField (g.raw.getObjValD "company") "propertyIncome")
      let rest := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome - land)
      [charge .cit "Income tax (companies)" (rest + land) id (fun _ => bp rest (citRate g.company) + bp land 2000)
        (statute := "Income Tax (Jersey) Law 1961 Part 9A: 0 % general rate, 10 % financial services companies, 20 % utility companies, large corporate retailers and income from Jersey land" ++ s!" (tax year {y})")] ++ wht.charges g.company }

def base : GlobalModel := GlobalModel.ofCountry country

def model : GlobalModel :=
  { base with
    families := [citF 2025],
    notes := ["Jersey: no capital gains tax; company rate 0 % unless the company's flags or propertyIncome bring it in the 10 % or 20 % bands"],
    unsupported := fun _ g => if g.entity == .company && (g.company.flags.isEmpty) then [] else [] }

def plan : YearPlan :=
  { year := 2026, pit := .line (fun args c => (country26.computeWith args c).toJson) "gov.je 2026 tax allowances and Budget 2026 summary: exemption threshold GBP 21,250, independent taxation for all; standard rate 20 %, marginal rate 26 %; company rates unchanged",
    families := fun n => if n == "1200 company income tax" then .replace [citF 2026] else .unknown,
    notes := ["Jersey 2026: gov.je 2026 tax allowances and Budget 2026 summary: exemption threshold GBP 21,250, independent taxation for all; standard rate 20 %, marginal rate 26 %; company rates unchanged"] }

def model26 : GlobalModel := model.forYear plan

def dated : DatedModel := { base := model, years := [model26] }

#guard unitTax 2025 false 30000 == 2418
#guard unitTax 2025 false 100000 == 20000
#guard unitTax 2026 false 30000 == 2275
#guard taxOf 2025 { id := "m", adults := [{ age := 40, wages := 30000 }, { age := 40, wages := 10000 }], married := true } == 1768
#guard citRate { flags := ["financialServices"] } == 1000 && citRate {} == 0

end JeGlobal
