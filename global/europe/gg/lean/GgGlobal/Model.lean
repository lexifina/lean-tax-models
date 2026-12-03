import TaxKernel.Global2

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
def incomeOf (c : Canon) (i : Nat) (a : Adult) : Int :=
  let sh (x : Int) : Int := if c.adults.length == 2 then (if i == 0 then half1 x else half2 x) else x
  pos (a.wages + a.selfEmployment + a.pension + sh c.interest + sh c.dividends + sh c.rentalIncome)

def allowance (y : Nat) (x : Int) : Int :=
  let (pa, thr) : Int × Int := if y ≥ 2026 then (15200, 85000) else (14600, 82500)
  pos (pa - divR .down (pos (x - thr)) 5)

def unitTax (y : Nat) (x : Int) : Int := min 320000 (bp (pos (x - allowance y x)) 2000)

def taxOf (y : Nat) (c : Canon) : Int := isum (c.adults.zipIdx.map fun (a, i) => unitTax y (incomeOf c i a))

def out (y : Nat) (c : Canon) : Out :=
  let t := taxOf y c
  Out.make c "GG" "GBP" t (detail := [Out.d "taxYear" (y : Int), Out.d "income" (isum ((c.adults.zipIdx.map fun (a, i) => incomeOf c i a)))])
    (unsupported := ["social security contributions not modelled (incomplete)", "capital gains excluded; tax treatment not fully verified"]
      ++ (if c.children.isEmpty then [] else ["child and other personal reliefs not modelled"]))

def country : Country := { code := "GG", name := "Guernsey", currency := "GBP", year := "2025", compute := out 2025 }
def country26 : Country := { code := "GG", name := "Guernsey", currency := "GBP", year := "2026", compute := out 2026 }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain country args

/-! ## Company income tax -/

/-- Company rate from the company's activity flags. -/
def citRate (co : Company) : Int :=
  if co.flags.contains "utility" || co.flags.contains "largeRetailer" then 2000
  else if co.flags.contains "financialServices" then 1000 else 0

def wht : Wht := { name := "Withholding tax", rules := Wht.zeroOn [.dividend, .interest] "Income Tax (Guernsey) Law 1975: no tax withheld on dividends or interest paid to non-resident shareholders and lenders" }

def citF (y : Nat) : Family :=
  { name := "1200 company income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let land := pos (intField (g.raw.getObjValD "company") "propertyIncome")
      let rest := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome - land)
      [charge .cit "Income tax (companies)" (rest + land) id (fun _ => bp rest (citRate g.company) + bp land 2000)
        (statute := "Income Tax (Guernsey) Law 1975: company standard rate 0 %, company intermediate rate 10 % (banking, insurance, fiduciary, fund administration, investment management), company higher rate 20 % (Guernsey land and property, regulated utilities, large retailers)" ++ s!" (tax year {y})")] ++ wht.charges g.company }

def base : GlobalModel := GlobalModel.ofCountry country

/-- A missing person uses the documented default; a supplied person must be a nonnegative integer. -/
def recipientEncodingValid (g : CanonGlobal) (i : Nat) : Bool :=
  match (arrField g.raw "incomes")[i]? with
  | none => false
  | some item =>
    match item.getObjVal? "person" with
    | .error _ => true
    | .ok (.num n) => decide (n.mantissa ≥ 0) && n.mantissa % ((10 : Int) ^ n.exponent) == 0
    | .ok _ => false

/-- Route person-specific investment income to the adult identified by the income record. The MF layer adds
these records to household aggregates; subtract them here so its later fold preserves only the original aggregates.
Income Tax (Guernsey) Law 1975 s. 42A, inserted by the Income Tax (Independent Taxation) (Guernsey) (Amendment)
Ordinance 2020 s. 5, commenced 1 January 2023; grandfathered cap and allowance transfers remain unmodelled. -/
def routeRecordOwners (g : CanonGlobal) : Canon :=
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
             raw := let as := arrField c.raw "adults"
                    if r.person < as.size then c.raw.setObjVal! "adults"
                      (Json.arr (as.modify r.person fun a => a.setObjVal! "wages" (toJson (intField a "wages" + r.amount))))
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
  ((arrField g.household.raw "adults").toList.zipIdx).flatMap fun (a, i) =>
    (match a.getObjVal? "employerHousingValue" with
     | .ok _ => [s!"adult {i + 1}: employer-provided housing tax treatment not modelled"]
     | .error _ => []) ++
    (if intField a "employerPensionContribution" != 0 then
      [s!"adult {i + 1}: employer pension contribution tax treatment not modelled"] else []) ++
    (if intField a "benefitsInKind" != 0 then
      [s!"adult {i + 1}: ordinary employer benefits tax treatment not modelled"] else []) ++
    (if intField a "employeeShareBenefit" != 0 then
      [s!"adult {i + 1}: employee share benefit tax treatment not modelled"] else [])

def model : GlobalModel :=
  { base with
    route := routeRecordOwners,
    families := [citF 2025],
    notes := ["Guernsey: company rate 0 % unless the company's flags or propertyIncome bring it in the 10 % or 20 % bands"],
    unsupported := fun _ g => unreadIncomeRecords g ++ unreadEmployerBenefits g ++
      (if g.entity != .company && g.household.pensionContributions != 0 then ["member pension contribution relief not modelled"] else []) ++
      (if g.entity != .company && intField g.household.raw "mortgageInterest" != 0 then ["principal-residence mortgage interest relief not modelled"] else []) }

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
def ggAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (arrField g.raw "assets").toList.getD i Lean.Json.null

/-- Pence per assessable unit. -/
def ggTrpTariff (units : Int) : Int :=
  if units < 100 then 225 else if units < 150 then 232 else if units < 200 then 238 else if units < 300 then 313
  else if units < 400 then 394 else if units < 500 then 485 else 598

def trp26 : Family :=
  { name := "4100 Tax on Real Property (domestic)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let units := intField (ggAssetJson g i) "areaM2"
        if units ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Tax on Real Property (domestic building)" (divR .halfUp (ggTrpTariff units * units) 100)
          (event := s!"asset {i + 1}") (base := units)
          (statute := "Taxation of Real Property (Guernsey and Alderney) Ordinance, 2007; TRP Category Codes and Tariffs 2026: domestic 2.25 to 5.98 pounds per assessable unit (square metre of plan area) by size band")) }

def trpNotes26 (g : CanonGlobal) : List String :=
  let js := (arrField g.raw "assets").toList
  if (g.assets.zipIdx.any fun (a, i) => a.kind == .home && intField (js.getD i Lean.Json.null) "areaM2" ≤ 0) then
    ["4100 Tax on Real Property: a home without areaM2 (plan area in square metres) is not computed"] else []

-- Social Insurance (Guernsey) Law, 1978; States of Guernsey Leaflet 50 (effective 01.01.2026):
-- Class 1 employed person full rate 7.5% on gross earnings up to UEL GBP 196,560/yr (GBP 3,780/wk)
-- when earnings reach LEL GBP 9,984/yr (GBP 192/wk); exempt above pension age (66y 2m in 2026).
def sscEmployee26 : Family :=
  { name := "2100 Class 1 social insurance (employee)", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      match g.household.raw.getObjVal? "ggSocialInsurance" with
      | .ok (.bool true) =>
        g.household.adults.zipIdx.filterMap fun (a, i) =>
          if a.wages < 9984 || a.age ≥ 66 then none else
          let base := min a.wages 196560
          let amt := divR .halfUp (base * 750) BP
          some (flatCharge .sscEmployee "Class 1 social insurance (employee)" amt
            (event := s!"adult {i + 1}") (base := base)
            (statute := "Social Insurance (Guernsey) Law, 1978; States of Guernsey Leaflet 50 (01.01.2026): Class 1 employee 7.5% on gross earnings up to GBP 196,560/yr when at least GBP 9,984/yr, under pension age (66y 2m in 2026)"))
      | _ => [] }

def model26 : GlobalModel :=
  { model.forYear plan with
    families := (model.forYear plan).families ++ [trp26, sscEmployee26],
    unsupported := fun args g => (model.forYear plan).unsupported args g ++ trpNotes26 g }

def dated : DatedModel := { base := model, years := [model26] }

#guard unitTax 2025 30000 == 3080
#guard unitTax 2026 30000 == 2960
#guard allowance 2025 155500 == 0
#guard unitTax 2025 10000000 == 320000

end GgGlobal
