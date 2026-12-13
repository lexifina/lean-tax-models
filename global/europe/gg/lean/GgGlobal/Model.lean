import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed

/-! # Guernsey: personal income tax (the 1.x line) and company income tax, 2025 and 2026 (written by WA, cover)

Income Tax (Guernsey) Law 1975: individuals pay 20 % of income above the personal allowance (2025 GBP 14,600, 2026
GBP 15,200: gov.gg rates and allowances, Budget 2026), withdrawn by GBP 1 for every GBP 5 of income above GBP 82,500
(2025) / GBP 85,000 (2026); the tax on worldwide income is capped at GBP 320,000 (Budget 2026). Companies: 0 % company
standard rate; 10 % company intermediate rate (banking, insurance, fiduciary, fund administration and investment
management); 20 % company higher rate (Guernsey land and property income, regulated utilities, large retailers). Capital gains are excluded from this simplified computation; their full treatment is not verified.
-/

namespace GgGlobal
open TaxKernel TaxKernel.Global Lean

def bp (x r : Int) : Int := divR .down (x * r) BP

/-- Income of an adult: own earnings and pension, and a share of the household's interest, dividends and rent (equal
halves for two adults). Capital gains are excluded from this calculation; their legal treatment is not fully verified. -/
def incomeOf (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let sh (x : Int) : Int := if c.adults.length == 2 then (if i == 0 then half1 x else half2 x) else x
  pos (a.wages + a.selfEmployment + a.pension + sh c.interest + sh c.dividends + sh c.rentalIncome)

/-- Children qualifying for Guernsey Family Allowance (age under 18).
Family Allowances (Guernsey) Law, 1950; States of Guernsey guidance (gov.gg/familyallowance, 2026 rules):
payable for children under school leaving age, aligned from 1 September 2026 to the academic year in which
the child turns 18 (post-18 full-time education extension not separately flagged in HouseholdLine.Child). -/
def eligibleChildren (c : HouseholdLine) : Int :=
  ((c.children.filter fun ch => ch.age < 18).length : Int)

/-- Whether the household qualifies for the 2026 Charge of Children income tax allowance.
Income Tax (Guernsey) Law, 1975 s. 36; States of Deliberation Resolution (5 November 2025, Budget 2026
Proposition 22); Revenue Service Monetary Values 2026 (V2, 16 July 2026) and Rates & Allowances guidance
(gov.gg/RStax-rates-and-allowances): flat GBP 9,800 allowance (one per claimant) for a lone/single parent
not cohabiting with a spouse or partner who is eligible for Guernsey Family Allowance (including where
Family Allowance is not paid solely because gross household income is at or above GBP 125,000).
Not modelled: married/cohabiting couple incapacity carer exception and adult children in higher education. -/
def qualifiesChargeOfChildren (y : Nat) (c : HouseholdLine) : Bool :=
  y ≥ 2026 && c.adults.length == 1 && !c.married && eligibleChildren c > 0

/-- Guernsey Family Allowance (tax-free cash benefit) for 2026.
Family Allowances (Guernsey) Law, 1950; States of Deliberation Resolution (5 November 2025, P.2025/123
Resolution II.6) and States of Guernsey Leaflet 50 (Benefit Payment & Contribution Rates for 2026, p. 13):
GBP 18.40 per eligible child per week from 5 January 2026 (52 weeks = GBP 956.80/yr per child), payable
when gross household income is below GBP 125,000/yr. Guarded to tax year 2026+. -/
def familyAllowance (y : Nat) (c : HouseholdLine) (hhIncome : Int) : Int :=
  if y < 2026 || c.adults.isEmpty then 0 else
  let n := eligibleChildren c
  if n ≤ 0 || hhIncome ≥ 125000 then 0 else
  divR .halfUp (n * 52 * 1840) 100

/-- Charge of Children allowance 2026, GBP 9,800 (Revenue Service Monetary Values 2026; gov.gg/RStax-rates-and-allowances). -/
def ggChargeOfChildren26 : Int := 9800

/-- Personal allowance plus (for qualifying lone parents in 2026+) Charge of Children allowance (GBP 9,800),
withdrawn consecutively at GBP 1 per GBP 5 of income above the withdrawal threshold (GBP 85,000 in 2026;
gov.gg/wopa: Personal allowance withdrawn first, then Charge of children). -/
def allowanceWith (y : Nat) (chargeOfChildren : Bool) (x : Int) : Int :=
  let (pa, thr) : Int × Int := if y ≥ 2026 then (15200, 85000) else (14600, 82500)
  let coc : Int := if y ≥ 2026 && chargeOfChildren then ggChargeOfChildren26 else 0
  pos (pa + coc - divR .down (pos (x - thr)) 5)

def allowance (y : Nat) (x : Int) : Int := allowanceWith y false x

def unitTaxWith (y : Nat) (chargeOfChildren : Bool) (x : Int) : Int :=
  min 320000 (bp (pos (x - allowanceWith y chargeOfChildren x)) 2000)

def unitTax (y : Nat) (x : Int) : Int := unitTaxWith y false x

def taxOf (y : Nat) (c : HouseholdLine) : Int :=
  let coc := qualifiesChargeOfChildren y c
  isum (c.adults.zipIdx.map fun (a, i) => unitTaxWith y coc (incomeOf c i a))

def out (y : Nat) (c : HouseholdLine) : Out :=
  let hhIncome := isum (c.adults.zipIdx.map fun (a, i) => incomeOf c i a)
  let coc := qualifiesChargeOfChildren y c
  let t := taxOf y c
  let famAllow := familyAllowance y c hhIncome
  let det := [Out.d "taxYear" (y : Int), Out.d "income" hhIncome]
    ++ (if y ≥ 2026 && famAllow > 0 then [Out.d "familyAllowance" famAllow] else [])
    ++ (if y ≥ 2026 && coc then [Out.d "chargeOfChildrenAllowance" ggChargeOfChildren26] else [])
  let unsup :=
    (if y ≥ 2026 then ["Class 2 (self-employed) and Class 3 (non-employed) social insurance contributions not modelled"]
     else ["social security contributions not modelled (grade C)"])
    ++ ["capital gains excluded; tax treatment not fully verified"]
    ++ (if y < 2026 && !c.children.isEmpty then ["child and other personal reliefs not modelled"] else [])
  Out.make c "GG" "GBP" t (benefits := famAllow) (detail := det) (unsupported := unsup)

def country : Country := { code := "GG", name := "Guernsey", currency := "GBP", year := "2025", compute := out 2025 }
def country26 : Country := { code := "GG", name := "Guernsey", currency := "GBP", year := "2026", compute := out 2026 }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain country args

/-! ## Company income tax -/

/-- Company rate from the company's activity flags. -/
def citRate (co : Company) : Int :=
  if co.flags.contains "utility" || co.flags.contains "largeRetailer" then 2000
  else if co.flags.contains "financialServices" then 1000 else 0

def wht : Wht := { name := "Withholding tax", rules := Wht.zeroOn [.dividend, .interest] "Income Tax (Guernsey) Law 1975: no tax withheld on dividends or interest paid to non-resident shareholders and lenders" }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF (y : Nat) : Family :=
  { name := "1200 company income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let land := pos (intField (g.raw.getObjValD TaxKernel.K.«company».name) TaxKernel.K.«propertyIncome».name)
      let rest := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome - land)
      [charge .cit "Income tax (companies)" (rest + land) id (fun _ => bp rest (citRate g.company) + bp land 2000)
        (statute := "Income Tax (Guernsey) Law 1975: company standard rate 0 %, company intermediate rate 10 % (banking, insurance, fiduciary, fund administration, investment management), company higher rate 20 % (Guernsey land and property, regulated utilities, large retailers)" ++ s!" (tax year {y})")] ++ wht.charges g.company }

def base : GlobalModel := GlobalModel.ofCountry country

/-- A missing person uses the documented default; a supplied person must be a nonnegative integer. -/
def recipientEncodingValid (g : CanonGlobal) (i : Nat) : Bool :=
  match (arrField g.raw TaxKernel.K.«incomes».name)[i]? with
  | none => false
  | some item =>
    match item.getObjVal? TaxKernel.K.«person».name with
    | .error _ => true
    | .ok (.num n) => decide (n.mantissa ≥ 0) && n.mantissa % ((10 : Int) ^ n.exponent) == 0
    | .ok _ => false

/-- Route person-specific investment income to the adult identified by the income record. The MF layer adds
these records to household aggregates; subtract them here so its later fold preserves only the original aggregates.
Income Tax (Guernsey) Law 1975 s. 42A, inserted by the Income Tax (Independent Taxation) (Guernsey) (Amendment)
Ordinance 2020 s. 5, commenced 1 January 2023; grandfathered cap and allowance transfers remain unmodelled. -/
def routeRecordOwners (g : CanonGlobal) : HouseholdLine :=
  let c := base.route g
  if g.entity == .company then c else
  let rs := g.incomes.zipIdx.filter fun (x, _) =>
    x.kind == .interest || x.kind == .dividend || x.kind == .rent
  let omitted := if c.adults.length == 2 then rs else rs.filter fun (x, i) =>
    !recipientEncodingValid g i || decide (x.person ≥ c.adults.length)
  let sum (k : IncomeKind) := isum ((omitted.filter (fun (x, _) => x.kind == k)).map (fun (x, _) => x.amount))
  let c := { c with interest := c.interest - sum .interest, dividends := c.dividends - sum .dividend,
                     rentalIncome := c.rentalIncome - sum .rent }
  if c.adults.length != 2 then c else
  let valid := rs.filter fun (x, i) => recipientEncodingValid g i && decide (x.person < c.adults.length)
  valid.foldl (fun c (r, _) =>
    { c with adults := c.adults.zipIdx.map (fun (a, i) => if i == r.person then { a with wages := a.wages + r.amount } else a),
             raw := let as := arrField c.raw TaxKernel.K.«adults».name
                    if r.person < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name
                      (Json.arr (as.modify r.person fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (intField a TaxKernel.K.«wages».name + r.amount))))
                    else c.raw }) c

/-- Report individual income-record kinds not read by the current household income route. -/
def unreadIncomeRecords (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.incomes.zipIdx.flatMap fun (r, i) =>
    if r.amount != 0 && [IncomeKind.wages, .selfEmployment, .pension, .royalty, .services, .other].contains r.kind then
      [s!"income {i + 1}: {r.kind.name} record not modelled in individual income tax"]
    else if r.amount != 0 && [IncomeKind.interest, .dividend, .rent].contains r.kind &&
        !recipientEncodingValid g i then
      [s!"income {i + 1}: recipient is malformed; record not modelled"]
    else if r.amount != 0 && [IncomeKind.interest, .dividend, .rent].contains r.kind &&
        decide (r.person ≥ g.household.adults.length) then
      [s!"income {i + 1}: recipient is not a household adult; record not modelled"]
    else []

/-- Report supplied employer benefits whose individual tax treatment is not modelled. -/
def unreadEmployerBenefits (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  ((arrField g.household.raw TaxKernel.K.«adults».name).toList.zipIdx).flatMap fun (a, i) =>
    (match a.getObjVal? TaxKernel.K.«employerHousingValue».name with
     | .ok _ => [s!"adult {i + 1}: employer-provided housing tax treatment not modelled"]
     | .error _ => []) ++
    (if intField a TaxKernel.K.«employerPensionContribution».name != 0 then
      [s!"adult {i + 1}: employer pension contribution tax treatment not modelled"] else []) ++
    (if intField a TaxKernel.K.«benefitsInKind».name != 0 then
      [s!"adult {i + 1}: ordinary employer benefits tax treatment not modelled"] else []) ++
    (if intField a TaxKernel.K.«employeeShareBenefit».name != 0 then
      [s!"adult {i + 1}: employee share benefit tax treatment not modelled"] else [])

def model : GlobalModel :=
  { base with
    route := routeRecordOwners,
    families := [citF 2025],
    notes := ["Guernsey: company rate 0 % unless the company's flags or propertyIncome bring it in the 10 % or 20 % bands"],
    unsupported := fun _ g => unreadIncomeRecords g ++ unreadEmployerBenefits g ++
      (if g.entity != .company && g.household.pensionContributions != 0 then ["member pension contribution relief not modelled"] else []) ++
      (if g.entity != .company && intField g.household.raw TaxKernel.K.«mortgageInterest».name != 0 then ["principal-residence mortgage interest relief not modelled"] else []) }

def plan : YearPlan :=
  { year := 2026, pit := .line (fun args c => (country26.computeWith args c).toJson) "gov.gg Budget 2026: personal allowance GBP 15,200, withdrawal above GBP 85,000 at GBP 1 per GBP 5, worldwide cap GBP 320,000; rate 20 %; company rates unchanged",
    families := fun n => if n == "1200 company income tax" then .replace [citF 2026] else .unknown,
    notes := ["Guernsey 2026: gov.gg Budget 2026: personal allowance GBP 15,200, withdrawal above GBP 85,000 at GBP 1 per GBP 5, worldwide cap GBP 320,000; rate 20 %; company rates unchanged"] }

/-- Tax on Real Property on a dwelling (2 Dec 2026). The Taxation of Real Property (Guernsey and Alderney) Ordinance,
2007, as applied by the States of Guernsey Cadastre (gov.gg/cadastre, read 2 Dec 2026): «1 square metre of built
property or 50 square metres of land = 1 TRP unit», payable by the owner; «Tax on Real Property (TRP) Category
Codes and Tariffs 2026 - Guernsey» (gov.gg document 196847), domestic whole unit or flat, local market and open
market alike, pounds per assessable unit by plan area: less than 100 units 2.25; 100 to 149 2.32; 150 to 199 2.38;
200 to 299 3.13; 300 to 399 3.94; 400 to 499 4.85; 500 and over 5.98. The tariff of the band of the plan area
applies to every unit. The plan area is the asset's `areaM2`; without it nothing is booked and the line is listed.
Not modelled: the land tariff (50 square metres a unit), parish rates, and document duty on a purchase (its rate
schedule was not readable on an official host on 2 Dec 2026). -/
def ggAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (arrField g.raw TaxKernel.K.«assets».name).toList.getD i Lean.Json.null

/-- Pence per assessable unit. -/
def ggTrpTariff (units : Int) : Int :=
  if units < 100 then 225 else if units < 150 then 232 else if units < 200 then 238 else if units < 300 then 313
  else if units < 400 then 394 else if units < 500 then 485 else 598

def trp26 : Family :=
  { name := "4100 Tax on Real Property (domestic)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let units := intField (ggAssetJson g i) TaxKernel.K.«areaM2».name
        if units ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Tax on Real Property (domestic building)" (divR .halfUp (ggTrpTariff units * units) 100)
          (event := s!"asset {i + 1}") (base := units)
          (statute := "Taxation of Real Property (Guernsey and Alderney) Ordinance, 2007; TRP Category Codes and Tariffs 2026: domestic 2.25 to 5.98 pounds per assessable unit (square metre of plan area) by size band")) }

def trpNotes26 (g : CanonGlobal) : List String :=
  let js := (arrField g.raw TaxKernel.K.«assets».name).toList
  if (g.assets.zipIdx.any fun (a, i) => a.kind == .home && intField (js.getD i Lean.Json.null) TaxKernel.K.«areaM2».name ≤ 0) then
    ["4100 Tax on Real Property: a home without areaM2 (plan area in square metres) is not computed"] else []

-- Social Insurance (Guernsey) Law, 1978, ss. 5, 6, 8;
-- Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 (approved 26 Nov 2025,
-- States Resolution III; in force 1 Jan 2026 per s. 13(2); applicable in Guernsey, Alderney, Herm
-- and Jethou per s. 12):
--   s. 1(a): primary (employee) Class 1 contribution rate = 7.5% (750 bp)
--   s. 1(b): secondary (employer) Class 1 contribution rate = 7.1% (710 bp)
--   s. 2(a)-(b): upper earnings limit = GBP 3,780/wk, GBP 16,380/mo = GBP 196,560/yr
-- States of Guernsey Leaflet 50 (effective 01.01.2026, pp. 19-20):
--   lower earnings limit = GBP 192/wk, GBP 832/mo = GBP 9,984/yr (charged on whole gross earnings
--   once LEL is reached, capped at UEL);
--   primary Class 1 applies over school-leaving age (16) and under pension age (66y 2m-4m in 2026,
--   modelled as integer age < 66); secondary Class 1 applies over school-leaving age including
--   over pension age ("Employer only: 7.1%").
-- Conditions not modelled: weekly/monthly pay-period aggregation, multiple employments, Sark
-- territorial exclusion, Class 2 (self-employed), Class 3 (non-employed), and private-company
-- dividend rules (Social Insurance (Contributions) Regulations 2000 reg. 8(5)(c)).
def ggSsc26Lel : Int := 9984
def ggSsc26Uel : Int := 196560

def ggSscEmployee26Amt (a : Adult) : Int :=
  if a.wages < ggSsc26Lel || a.age < 16 || a.age ≥ 66 then 0
  else divR .halfUp (min a.wages ggSsc26Uel * 750) BP

def ggSscEmployer26Amt (a : Adult) : Int :=
  if a.wages < ggSsc26Lel || a.age < 16 then 0
  else divR .halfUp (min a.wages ggSsc26Uel * 710) BP

def sscEmployee26 : Family :=
  { name := "2100 Class 1 social insurance (employee)", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let amt := ggSscEmployee26Amt a
        if amt == 0 then none else
        let base := min a.wages ggSsc26Uel
        some (flatCharge .sscEmployee "Class 1 social insurance (employee)" amt
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity) (base := base)
          (statute := "Social Insurance (Guernsey) Law, 1978 ss. 5-6; Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 ss. 1(a), 2, 12, 13(2) (in force 01.01.2026); States of Guernsey Leaflet 50 (01.01.2026): primary Class 1 rate 7.5% on gross earnings up to GBP 196,560/yr when at least GBP 9,984/yr, over school-leaving age and under pension age")) }

def sscEmployer26 : Family :=
  { name := "2200 Class 1 social insurance (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let amt := ggSscEmployer26Amt a
        if amt == 0 then none else
        let base := min a.wages ggSsc26Uel
        some (flatCharge .sscEmployer "Class 1 social insurance (employer)" amt
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (base := base)
          (statute := "Social Insurance (Guernsey) Law, 1978 ss. 5-6; Social Insurance (Rates of Contributions and Benefits, etc.) Ordinance, 2025 ss. 1(b), 2, 12, 13(2) (in force 01.01.2026); States of Guernsey Leaflet 50 (01.01.2026): secondary Class 1 rate 7.1% on gross earnings up to GBP 196,560/yr when at least GBP 9,984/yr, over school-leaving age (including over pension age)")) }

def model26 : GlobalModel :=
  { model.forYear plan with
    families := (model.forYear plan).families ++ [trp26, sscEmployee26, sscEmployer26],
    unsupported := fun args g => (model.forYear plan).unsupported args g ++ trpNotes26 g }

def dated : DatedModel := { base := model, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard unitTax 2025 30000 == 3080
#guard unitTax 2026 30000 == 2960
#guard allowance 2025 155500 == 0
#guard unitTax 2025 10000000 == 320000
#guard allowanceWith 2026 true 85000 == 25000
#guard allowanceWith 2026 true 161000 == 9800
#guard allowanceWith 2026 true 210000 == 0
#guard unitTaxWith 2026 true 40000 == 3000
#guard familyAllowance 2026 { id := "t", children := [{ age := 5 }, { age := 8 }, { age := 12 }] } 70000 == 2870
#guard familyAllowance 2026 { id := "t", children := [{ age := 5 }] } 124999 == 957
#guard familyAllowance 2026 { id := "t", children := [{ age := 5 }] } 125000 == 0
#guard familyAllowance 2025 { id := "t", children := [{ age := 5 }] } 40000 == 0
#guard ggSscEmployee26Amt { wages := 9983 } == 0
#guard ggSscEmployer26Amt { wages := 9983 } == 0
#guard ggSscEmployee26Amt { wages := 9984 } == 749
#guard ggSscEmployer26Amt { wages := 9984 } == 709
#guard ggSscEmployee26Amt { wages := 38000 } == 2850
#guard ggSscEmployer26Amt { wages := 38000 } == 2698
#guard ggSscEmployee26Amt { wages := 250000 } == 14742
#guard ggSscEmployer26Amt { wages := 250000 } == 13956
#guard ggSscEmployee26Amt { age := 67, wages := 38000 } == 0
#guard ggSscEmployer26Amt { age := 67, wages := 38000 } == 2698
#guard ggSscEmployee26Amt { age := 15, wages := 38000 } == 0
#guard ggSscEmployer26Amt { age := 15, wages := 38000 } == 0

/- O9 pins (13 Dec 2026). Expected values worked by hand from the 2026 texts cited. -/
-- provenance: statute (gov.gg/familyallowance: "Payments will end in July of the year in which a child turns 18"; Family Allowances Ordinance 2025: GBP 18.40/wk; 52 x 18.40 = 956.80 -> 957; age 18 -> 0)
#guard familyAllowance 2026 { id := "t", children := [{ age := 17 }] } 124999 == 957
#guard familyAllowance 2026 { id := "t", children := [{ age := 18 }] } 124999 == 0
-- provenance: statute (Revenue Service Monetary Values 2026: Charge of Children GBP 9,800; display detail of a lone parent with a child aged 5)
#guard ((out 2026 { id := "t", adults := [{ wages := 40000 }], children := [{ age := 5 }] }).detail.contains ("chargeOfChildrenAllowance", toJson (9800 : Int)))
-- provenance: statute (gov.gg/companytax, saved law/gg_companytax_20261213: "company intermediate rate (10%) applies to income from banking business ..."; 1,234,567 x 10 % = 123,456.7 -> bp 123456)
#guard citRate { flags := ["financialServices"] } == 1000
#guard bp 1234567 (citRate { flags := ["financialServices"] }) == 123456
-- provenance: statute (TRP Category Codes and Tariffs 2026, saved law/gg_trp_tariffs_2026_20261213, lines B1.0-B1.1.5: 2.25 <100; 2.32 100-149; 2.38 150-199; 3.13 200-299; 3.94 300-399; 4.85 400-499; 5.98 500+ pounds per unit)
#guard ggTrpTariff 99 == 225
#guard ggTrpTariff 100 == 232
#guard ggTrpTariff 149 == 232
#guard ggTrpTariff 150 == 238
#guard ggTrpTariff 199 == 238
#guard ggTrpTariff 200 == 313
#guard ggTrpTariff 299 == 313
#guard ggTrpTariff 300 == 394
#guard ggTrpTariff 399 == 394
#guard ggTrpTariff 400 == 485
#guard ggTrpTariff 499 == 485
#guard ggTrpTariff 500 == 598
-- provenance: statute (TRP 2026: 123 units x GBP 2.32 = GBP 285.36 -> 285)
#guard divR .halfUp (ggTrpTariff 123 * 123) 100 == 285
-- provenance: statute (Leaflet 50, 2026: primary Class 1 over school-leaving age (16) and under pension age (modelled < 66); 38,000 x 7.5 % = 2,850; secondary 38,000 x 7.1 % = 2,698 from age 16)
#guard ggSscEmployee26Amt { age := 16, wages := 38000 } == 2850
#guard ggSscEmployee26Amt { age := 65, wages := 38000 } == 2850
#guard ggSscEmployee26Amt { age := 66, wages := 38000 } == 0
#guard ggSscEmployer26Amt { age := 16, wages := 38000 } == 2698

end GgGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : GgGlobal.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : GgGlobal.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : GgGlobal.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
