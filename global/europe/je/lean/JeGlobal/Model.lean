import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed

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
def incomeOf (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let sh (x : Int) : Int := if c.adults.length == 2 then (if i == 0 then half1 x else half2 x) else x
  pos (a.wages + a.selfEmployment + a.pension + sh c.interest + sh c.dividends + sh c.rentalIncome)

def threshold (y : Nat) (joint : Bool) : Int :=
  if y ≥ 2026 then 21250 else if joint then 33200 else 20700

/-- Lower of 20 % of income and 26 % of the income above the exemption threshold. -/
def unitTax (y : Nat) (joint : Bool) (x : Int) : Int := min (bp x 2000) (bp (pos (x - threshold y joint)) 2600)

def taxOf (y : Nat) (c : HouseholdLine) : Int :=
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
of gross income up to the upper annual income limit (para. 2: the annual equivalent of the Class 1 upper monthly earnings limit for the year, 12 x GBP 27,632 in 2026); para.
3(6)(b): the LTC percentage is 1.5 %. Booked as an employee social contribution (2100). -/

def art95Child (age : Nat) : Bool := decide (age < 19)
def art98AChild (age : Nat) : Bool := decide (age < 19)

def threshold26 (kids : Nat) (lone : Bool) : Int := 21250 + 3950 * (kids : Int) + (if lone then 5900 else 0)

def unitTax26 (thr x : Int) : Int := min (bp x 2000) (bp (pos (x - thr)) 2600)

/-- Class 1 upper monthly earnings limit for 2026 as an annual figure (gov.je 2026 limits: GBP 27,632 a month; base
figure £20,800 in Sch. 1A para. 2(1)(c), indexed every 1 January under para. 2(3)). Sch. 1C para. 2: the LTC upper
annual income limit is "the annual equivalent of the upper monthly earnings limit for Class 1 contributions for the
year". -/
def class1Uel26 : Int := 12 * 27632

def ltc26 (x tax : Int) : Int := min (bp tax 750) (bp (min x class1Uel26) 150)

/-- Per adult (income, tax): one adult takes every child; two adults split the children's increases to minimise tax. -/
def people26 (c : HouseholdLine) : List (Int × Int) :=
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

def out26 (c : HouseholdLine) : Out :=
  let ps := people26 c
  Out.make c "JE" "GBP" (isum (ps.map (·.2))) (employeeSocial := isum (ps.map fun (x, t) => ltc26 x t))
    (detail := [Out.d "taxYear" 2026, Out.d "income" (isum (ps.map (·.1)))])
    (unsupported := ["Class 2 social security contributions (self-employed and non-employed) not modelled (grade C); Class 1 primary and secondary contributions and the long-term care contribution are modelled",
      "capital gains: no capital gains tax (not income)"])

def out (y : Nat) (c : HouseholdLine) : Out :=
  if y ≥ 2026 then out26 c else
  let t := taxOf y c
  Out.make c "JE" "GBP" t (detail := [Out.d "taxYear" (y : Int), Out.d "income" (isum ((c.adults.zipIdx.map fun (a, i) => incomeOf c i a)))])
    (unsupported := ["social security contributions not modelled (grade C)", "capital gains: no capital gains tax (not income)"]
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

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF (y : Nat) : Family :=
  { name := "1200 company income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let land := pos (intField (g.raw.getObjValD TaxKernel.K.«company».name) TaxKernel.K.«propertyIncome».name)
      let rest := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome - land)
      [charge .cit "Income tax (companies)" (rest + land) id (fun _ => bp rest (citRate g.company) + bp land 2000)
        (statute := "Income Tax (Jersey) Law 1961 Part 9A: 0 % general rate, 10 % financial services companies, 20 % utility companies, large corporate retailers and income from Jersey land" ++ s!" (tax year {y})")] ++ wht.charges g.company }

def base : GlobalModel := GlobalModel.ofCountry country

def model : GlobalModel :=
  { base with
    families := [citF 2025],
    notes := ["Jersey: no capital gains tax; company rate 0 % unless the company's flags or propertyIncome bring it in the 10 % or 20 % bands"],
    unsupported := fun _ g => if g.entity == .company && (g.company.flags.isEmpty) then [] else [] }

/-! ## 2026: Class 1 social security contributions

Social Security (Jersey) Law 1974 (consolidated, jerseylaw.je 26.900, in force 1 Jan 2026):
* Art. 3(1), (2)(a): insured persons who have attained school leaving age (16; Education (Jersey) Law 1999 Art. 2) in
  Class 1 employment under a contract of service;
* Art. 5(3), (3A), (4): where monthly earnings in an employment equal or exceed the Class 1 minimum earnings threshold
  (MET), primary (employee) and secondary (employer) Class 1 contributions are payable on the whole earnings in
  accordance with Schedule 1A;
* Art. 7(2): employer cannot deduct secondary Class 1 contributions from the employee's earnings;
* Sch. 1A para. A1, para. 2: MET, standard monthly earnings limit (SEL) and upper monthly earnings limit (UEL) are
  indexed on 1 January each year; 2026 published monthly limits (gov.je HistoricContributionRates.aspx and archived
  gov.je tables.aspx of 14 Jun 2026): MET £618/month (£7,416/yr), SEL £6,062/month (£72,744/yr), UEL £27,632/month
  (£331,584/yr);
* Sch. 1A para. 3(1): primary Class 1 = 0.8 % (Health Insurance Fund) + 5.2 % (Social Security Fund) = 6.0 % of
  earnings not exceeding SEL;
* Sch. 1A para. 3(2): secondary Class 1 = 1.2 % (Health Insurance Fund) + 5.3 % (Social Security Fund) = 6.5 % of
  earnings not exceeding SEL, plus 2.5 % of earnings exceeding SEL up to UEL;
* Social Security (Contributions) (Jersey) Order 1975 (jerseylaw.je 26.900.24) Art. 7(1)(b), 7(3) and Law 1974
  Sch. 1AA: primary Class 1 ceases upon attaining pensionable age (66 in 2026, whole-year approximation; 66 years and
  2 months for persons born Jan–Oct 1960), while secondary Class 1 remains payable by the employer. -/

def class1Met26 : Int := 12 * 618
def class1Sel26 : Int := 12 * 6062

def class1Primary26 (a : Adult) : Int :=
  if a.wages < class1Met26 || a.age < 16 || a.age ≥ 66 then 0
  else bp (min a.wages class1Sel26) 600

def class1Secondary26 (a : Adult) : Int :=
  if a.wages < class1Met26 || a.age < 16 then 0
  else bp (min a.wages class1Sel26) 650 + bp (pos (min a.wages class1Uel26 - class1Sel26)) 250

def sscEmployee26 : Family :=
  { name := "2100 Class 1 social security (employee)", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let amt := class1Primary26 a
        if amt == 0 then none else
        some (flatCharge .sscEmployee "Class 1 social security (employee)" amt
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
          (base := min a.wages class1Sel26)
          (statute := "Social Security (Jersey) Law 1974 Arts. 3, 5, Sch. 1A para. 3(1); Order 1975 Art. 7(1)(b); gov.je 2026 limits: primary Class 1 rate 6.0 % (0.8 % HIF + 5.2 % SSF) on wages up to GBP 72,744/yr (GBP 6,062/mo SEL) when at least GBP 7,416/yr (GBP 618/mo MET), age 16 to under 66")) }

def sscEmployer26 : Family :=
  { name := "2200 Class 1 social security (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let amt := class1Secondary26 a
        if amt == 0 then none else
        some (flatCharge .sscEmployer "Class 1 social security (employer)" amt
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (base := min a.wages class1Uel26)
          (statute := "Social Security (Jersey) Law 1974 Arts. 3, 5, 7(2), Sch. 1A para. 3(2); Order 1975 Art. 7(3); gov.je 2026 limits: secondary Class 1 rate 6.5 % (1.2 % HIF + 5.3 % SSF) up to GBP 72,744/yr (GBP 6,062/mo SEL) plus 2.5 % from SEL to GBP 331,584/yr (GBP 27,632/mo UEL) when at least GBP 7,416/yr (GBP 618/mo MET), age 16+")) }

def plan : YearPlan :=
  { year := 2026, pit := .line (fun args c => (country26.computeWith args c).toJson) "gov.je 2026 tax allowances and Budget 2026 summary: exemption threshold GBP 21,250, independent taxation for all; standard rate 20 %, marginal rate 26 %; company rates unchanged",
    families := fun n => if n == "1200 company income tax" then .replace [citF 2026] else .unknown,
    extra := [sscEmployee26, sscEmployer26],
    notes := ["Jersey 2026: gov.je 2026 tax allowances and Budget 2026 summary: exemption threshold GBP 21,250, independent taxation for all; standard rate 20 %, marginal rate 26 %; company rates unchanged; Class 1 social security (Social Security (Jersey) Law 1974 Sch. 1A; gov.je 2026 limits: MET GBP 7,416/yr, SEL GBP 72,744/yr, UEL GBP 331,584/yr; primary 6.0 % up to SEL, secondary 6.5 % up to SEL + 2.5 % SEL to UEL)"] }

def model26 : GlobalModel := model.forYear plan

def dated : DatedModel := { base := model, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard unitTax 2025 false 30000 == 2418
#guard unitTax 2025 false 100000 == 20000
#guard unitTax 2026 false 30000 == 2275
-- the calculator's cases (JE_xhowtaxwork P02): a lone parent of one child aged 8
-- provenance: official-example (cited, unverified)
#guard unitTax26 (threshold26 1 true) 91138 == 15609 && ltc26 91138 15609 == 1170
#guard unitTax26 (threshold26 1 true) 50000 == 4914 && ltc26 50000 4914 == 368
#guard taxOf 2025 { id := "m", adults := [{ age := 40, wages := 30000 }, { age := 40, wages := 10000 }], married := true } == 1768
#guard citRate { flags := ["financialServices"] } == 1000 && citRate {} == 0
#guard class1Primary26 { age := 40, wages := 7415 } == 0 && class1Secondary26 { age := 40, wages := 7415 } == 0
#guard class1Primary26 { age := 40, wages := 7416 } == 444 && class1Secondary26 { age := 40, wages := 7416 } == 482
#guard class1Primary26 { age := 40, wages := 19000 } == 1140 && class1Secondary26 { age := 40, wages := 19000 } == 1235
#guard class1Primary26 { age := 40, wages := 38000 } == 2280 && class1Secondary26 { age := 40, wages := 38000 } == 2470
#guard class1Primary26 { age := 40, wages := 76000 } == 4364 && class1Secondary26 { age := 40, wages := 76000 } == 4809
#guard class1Primary26 { age := 40, wages := 190000 } == 4364 && class1Secondary26 { age := 40, wages := 190000 } == 7659
#guard class1Primary26 { age := 40, wages := 350000 } == 4364 && class1Secondary26 { age := 40, wages := 350000 } == 11199
#guard class1Primary26 { age := 66, wages := 38000 } == 0 && class1Secondary26 { age := 66, wages := 38000 } == 2470
#guard class1Primary26 { age := 15, wages := 38000 } == 0 && class1Secondary26 { age := 15, wages := 38000 } == 0
#guard class1Primary26 { age := 40, selfEmployment := 38000 } == 0 && class1Secondary26 { age := 40, selfEmployment := 38000 } == 0

/- Pins (O3b, 13 Dec 2026). Arithmetic: bp x r = floor(x * r / 10000). -/
-- provenance: statute (ITL 1961 Art. 92C "26% of the amount by which the individual's total income exceeds that threshold"; 2025 threshold 20,700): 20 % of 22,000 = 4,400; 26 % of (22,000 - 20,700) = 26 % of 1,300 = 338; lower = 338
#guard unitTax 2025 false 22000 == 338
-- provenance: statute (ITL Art. 92A £21,250, Art. 95 £3,950 per child, Art. 98A £5,900; Art. 92C 26 %): threshold 21,250 + 2 x 3,950 + 5,900 = 35,050; 26 % of (41,357 - 35,050 = 6,307) = 1,639.82 -> 1,639; 20 % of 41,357 = 8,271.4; lower = 1,639
#guard unitTax26 (threshold26 2 true) 41357 == 1639
-- provenance: property (model approximation documented above: Art. 95(1) child under 16 or at full-time school, children 16 to 18 taken to be at school; Art. 98A(1AA) taken as under 19): age 18 counts, age 19 does not
#guard art95Child 18 && !art95Child 19 && art98AChild 18 && !art98AChild 19
-- provenance: statute (SSL 1974 Sch. 1C para. 3: lower of 1.5 % of income x proportion (= 7.5 % of the tax) and 1.5 % of min(gross, upper annual income limit); para. 2 limit = 12 x 27,632 = 331,584 (gov.je 2026 UEL, figure not saved)): option A 7.5 % of 82,469 = 6,185.175; option B 1.5 % of 331,584 = 4,973.76 -> 4,973; lower = 4,973
#guard ltc26 412345 82469 == 4973
-- provenance: statute (Sch. 1C para. 3(2),(3)): option A 7.5 % of 15,609 = 1,170.675 -> 1,170; option B 1.5 % of 91,138 = 1,367.07; lower = 1,170
#guard ltc26 91138 15609 == 1170
-- provenance: statute (SSL 1974 Sch. 1A para. 3: primary 0.8 % + 5.2 % = 6.0 % up to SEL; Order 1975: from age 16; limits as modelled from gov.je 2026, MET 7,416/yr, SEL 72,744/yr): age 16 wages 30,011: 6 % = 1,800.66 -> 1,800; age 15: 0
#guard class1Primary26 { age := 16, wages := 30011 } == 1800 && class1Primary26 { age := 15, wages := 30011 } == 0
-- provenance: statute (Sch. 1A para. 3(2): secondary 1.2 % + 5.3 % = 6.5 % up to SEL plus 2.5 % from SEL to UEL; gov.je 2026 SEL 72,744/yr, UEL 331,584/yr): 6.5 % of 72,744 = 4,728.36 -> 4,728; 2.5 % of (331,584 - 72,744 = 258,840) = 6,471; total 11,199; age 16 counts, age 15 pays 0
#guard class1Secondary26 { age := 16, wages := 412345 } == 11199 && class1Secondary26 { age := 15, wages := 412345 } == 0

end JeGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : JeGlobal.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : JeGlobal.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : JeGlobal.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
