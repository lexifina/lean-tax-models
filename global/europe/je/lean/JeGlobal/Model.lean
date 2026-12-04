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

/-! ## 2026: child threshold increases and the long-term care contribution (4 Dec 2026)

Income Tax (Jersey) Law 1961 (consolidated, jerseylaw.je 24.750):
* Art. 92A: the "low income threshold" is £21,250, plus any increase under Part 8;
* Art. 95(1): "in respect of each child ... an increase in his or her exemption threshold of £3,950" for a child "under
  the age of 16 years" or, if 16 or over, "receiving full-time instruction at any school" (children aged 16 to 18 are
  taken to be at school); Art. 95(6): two individuals entitled for one child apportion the increase as they agree (the
  split that minimises the household's tax is taken);
* Art. 98A(1), (1A): £5,900 more for an individual who "does not have a spouse or civil partner" and is resident with a
  child (98A(1AA): under 25 and in full-time education; taken as aged under 19); for two adults in one household the
  increase is not modelled (98A(3) limits it for a cohabiting couple).
Social Security (Jersey) Law 1974 Sch. 1C para. 3: the LTC contribution is the lower of option A, "the LTC percentage
of the person's taxable income", reduced "by the same proportion by which the amount of income tax payable ... is reduced
under" Art. 92C (so 1.5 % of income times tax over 20 % of income: 7.5 % of the tax), and option B, the LTC percentage
of gross income up to the upper annual income limit (para. 2: 12 times the £20,800 upper monthly earnings limit); para.
3(6)(b): the LTC percentage is 1.5 %. Booked as an employee social contribution (2100). -/

def art95Child (age : Nat) : Bool := decide (age < 19)
def art98AChild (age : Nat) : Bool := decide (age < 19)

def threshold26 (kids : Nat) (lone : Bool) : Int := 21250 + 3950 * (kids : Int) + (if lone then 5900 else 0)

def unitTax26 (thr x : Int) : Int := min (bp x 2000) (bp (pos (x - thr)) 2600)

def ltc26 (x tax : Int) : Int := min (bp tax 750) (bp (min x (12 * 20800)) 150)

/-- Per adult (income, tax): one adult takes every child; two adults split the children's increases to minimise tax. -/
def people26 (c : Canon) : List (Int × Int) :=
  let xs := c.adults.zipIdx.map fun (a, i) => incomeOf c i a
  let k := (c.children.filter fun ch => art95Child ch.age).length
  match xs with
  | [x] =>
    let lone := !c.married && c.children.any (fun ch => art98AChild ch.age)
    [(x, unitTax26 (threshold26 k lone) x)]
  | [x1, x2] =>
    let split (j : Nat) : List (Int × Int) :=
      [(x1, unitTax26 (threshold26 j false) x1), (x2, unitTax26 (threshold26 (k - j) false) x2)]
    let total (ps : List (Int × Int)) : Int := isum (ps.map (·.2))
    (List.range (k + 1)).foldl (fun best j => let ps := split j; if total ps < total best then ps else best) (split 0)
  | _ => xs.map fun x => (x, unitTax26 (threshold26 0 false) x)

def out26 (c : Canon) : Out :=
  let ps := people26 c
  Out.make c "JE" "GBP" (isum (ps.map (·.2))) (employeeSocial := isum (ps.map fun (x, t) => ltc26 x t))
    (detail := [Out.d "taxYear" 2026, Out.d "income" (isum (ps.map (·.1)))])
    (unsupported := ["Class 1 and Class 2 social security contributions not modelled (incomplete); the long-term care contribution is modelled",
      "capital gains: no capital gains tax (not income)"])

def out (y : Nat) (c : Canon) : Out :=
  if y ≥ 2026 then out26 c else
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
-- the calculator's cases (JE_xhowtaxwork P02): a lone parent of one child aged 8
#guard unitTax26 (threshold26 1 true) 91138 == 15609 && ltc26 91138 15609 == 1170
#guard unitTax26 (threshold26 1 true) 50000 == 4914 && ltc26 50000 4914 == 368
#guard taxOf 2025 { id := "m", adults := [{ age := 40, wages := 30000 }, { age := 40, wages := 10000 }], married := true } == 1768
#guard citRate { flags := ["financialServices"] } == 1000 && citRate {} == 0

end JeGlobal
