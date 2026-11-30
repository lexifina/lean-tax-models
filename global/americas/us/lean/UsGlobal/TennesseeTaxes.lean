import UsGlobal.Pit

/-!
# Tennessee: franchise and excise, business tax, sales and use, recordation and selected excises on stated amounts
(usb3b, 30 Nov 2026)

Official text read (each read through its archived copy of the
official Department of Revenue page or manual, which quotes and cites the statute):
- Franchise & Excise Tax Manual, June 2025 (tn.gov/content/dam/tn/revenue/documents/tax_manuals/june-2025/
  Frachise-Excise-Tax-Manual.pdf): "The franchise tax rate is 25 cents per $100, or .25% of a taxpayer's net worth"
  (§ 67-4-2106(a)); "The minimum franchise tax payable each year is $100" (§ 67-4-2119); "Tennessee imposes a 6.5%
  corporate excise tax on the fiscal year net earnings" (§ 67-4-2007(a)); excise standard deduction "equal to the
  lesser of the taxpayer's net earnings (computed without the standard deduction) or $50,000", tax years ending on or
  after December 31, 2024 (Public Chapter 377 (2023)); "For tax years ending on or after December 31, 2025, the
  standard apportionment formula will consist of the sales factor only" (§ 67-4-2012(i)); loss "may be carried
  forward 15 years" (§ 67-4-2006(c)); bonus depreciation conformity for assets bought from January 1, 2023 (no
  adjustment); general partnerships and sole proprietors not subject; FONCE (§ 67-4-2008(a)): LLC, LP or LLP, 95 %
  family owned, at least 66.67 % of activity passive investment income or farming: exempt; industrial machinery
  credit (§ 67-4-2009(3)) "generally 1% of the purchase price", "limited to 50% of the combined franchise and excise
  tax liability"; job tax credit (§ 67-4-2109(b)) "$4,500 per each new Tennessee job created", "can offset up to 50%
  of the combined franchise and excise tax", minimum $500,000 investment and 25 jobs (tier 1-2), 20 (tier 3), 10
  (tier 4).
- Business Tax Manual, June 2026 (.../june-2026/business-tax.pdf): rates of § 67-4-709 by classification, minimum
  tax $22 (§ 67-4-714(a)), Classification 5A 1/10 of 1 % (Public Chapter 377 (2023)), minimum $450, maximum $1,500;
  receipts in a county below $100,000 exempt (§ 67-4-712(d)); county (state) tax § 67-4-704 and municipal tax
  § 67-4-705 at the same rates ("$44 if located in a city, as both city and state taxes are due").
- Sales and Use Tax Manual, August 2026 (.../august-2026/sales-use-tax-manual.pdf): general state rate 7 %
  (§ 67-6-202), food and food ingredients 4.0 % (§ 67-6-228(a)), aviation fuel 4.25 % (§ 67-6-217), industrial
  energy fuel for manufacturers 1.5 % (§ 67-6-206(b)), state single article tax 2.75 % on the price between $1,600
  and $3,200, local option rate (1.5 % to 2.75 %, stated) on the first $1,600 of a single article (§ 67-6-702),
  specified digital products at the standard local rate 2.5 % (§ 67-6-702(d)); use tax at the same rates (§ 67-6-203).
- Recordation tax rates page (.../revenue/taxes/local-taxes/recordation-taxes/due-date-tax-rate.html): "Realty
  transfer tax $0.37 per $100 of purchase price"; "Mortgage tax $0.115 per $100 of indebtedness. (The first $2,000 of
  the debt is exempt from taxation.)" (§ 67-4-409(a), (b)).
- Tobacco Tax Manual June 2025: cigarettes $0.62 per pack of 20 (§ 67-4-1004(a)); other tobacco products 6.6 % of
  the wholesale cost (§ 67-4-1005). Alcohol Tax Manual June 2025: wine $1.21, spirits $4.40 per gallon (§ 57-3-302);
  beer barrelage $4.29 (§ 57-5-201(a)), wholesale beer tax $35.60 per 31-gallon barrel (§ 57-6-103(a)); liquor by the
  drink 15 % of the sales price (§ 57-4-301(c)). Motor Fuel Manual Aug 2025: gasoline $0.26, diesel $0.27 per gallon
  (§§ 67-3-201, -202), special privilege tax $0.01 (§ 67-3-203), environmental assurance fee $0.004 (§ 67-3-204),
  compressed natural gas $0.21 per gallon equivalent (§ 67-3-1101). Oil and tire fees page: $1.35 per tire
  (§ 67-4-1603(a)). Hemp Tax Manual June 2026: 6 % on retail sales of hemp-derived cannabinoid products from July 1,
  2023 (§ 67-6-232), repealed from January 1, 2026 by Public Chapter 526 (2025). Gross Receipts Tax - Bottlers
  manual: 1.9 % (§ 67-4-402(b)).

Optional and absent by default: a line without the keys below gets no charge.

| Key | Provision |
|---|---|
| company `tnFae` {`netEarnings`, `netWorth`, `tnSales`, `totalSales`, `nolCarryforward`, `entityType`, `passiveOrFarmIncomePct`, `industrialMachineryPurchases`, `newQualifiedJobs`, `capitalInvestment`, `jtcTier`} | §§ 67-4-2006, -2007, -2008, -2009(3), -2012(i), -2106(a), -2109(b), -2119 |
| company `tnBusinessTax` {`classification` (1A..1E, 2, 3, 4, 5A, 5B), `retailGross`, `wholesaleGross`, `grossIncome`, `inMunicipality`} | §§ 67-4-704, -705, -709, -712(d), -714(a) |
| household or line `tnSalesUse` {`general`, `groceries`, `preparedFood`, `aviationFuel`, `manufacturerEnergy`, `software`, `digitalProducts`, `outOfStatePurchases`, `singleArticles` [prices], `localRateBp`, exempt: `prescriptionDrugs`, `residentialElectricity`, `industrialMachinery`, `farmEquipment` (with `qualifiedFarmer`)} | §§ 67-6-202, -203, -206, -207, -217, -228, -231, -233, -320, -334, -702 |
| household or line `tnRecordation` {`transferValue`, `mortgageDebt`} | § 67-4-409(a), (b) |
| household, line or company `tnExcise` {`cigarettePacks20`, `otherTobaccoWholesaleCost`, `wineGallons`, `spiritsGallons`, `beerBarrels`, `wholesaleBeerBarrels`, `mixedDrinkReceipts`, `gasolineGallons`, `dieselGallons`, `cngGallonEquivalents`, `newTires`, `hempCannabinoidSales`, `bottlerGrossReceipts`} | as listed above |
-/
namespace UsGlobal.TennesseeTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-! ## Franchise and excise taxes (company `tnFae`) -/

/-- § 67-4-2012(i): for tax years ending on or after December 31, 2025, the sales factor only. Applied when both
`tnSales` and `totalSales` are stated; otherwise the stated amounts are taken as already apportioned. -/
def apportion (o : Json) (x : Int) : Int :=
  if has o "tnSales" && has o "totalSales" && intField o "totalSales" > 0 then
    divR .halfUp (x * pos (intField o "tnSales")) (intField o "totalSales")
  else x

/-- Excise tax base: apportioned net earnings less the loss carryover (§ 67-4-2006(c), 15 years), then the standard
deduction of the lesser of the net earnings and $50,000 (Public Chapter 377 (2023); it cannot create a loss). -/
def exciseBase (o : Json) : Int :=
  let ne := apportion o (intField o "netEarnings")
  let afterLoss := ne - min (pos (intField o "nolCarryforward")) (pos ne)
  pos (afterLoss - min 50000 (pos afterLoss))

/-- § 67-4-2007(a): 6.5 percent. -/
def exciseTax (base : Int) : Int := divR .halfUp (pos base * 650) BP

/-- § 67-4-2106(a): 25 cents per $100 of net worth; § 67-4-2119: at least $100. -/
def franchiseTax (netWorth : Int) : Int := max 100 (divR .halfUp (pos netWorth * 25) BP)

/-- Not subject: general partnerships and sole proprietors (no limited liability); FONCE exempt (§ 67-4-2008(a)):
`entityType` "FONCE" states the entity form and family ownership; the activity test is checked on
`passiveOrFarmIncomePct` (at least 66.67 %). -/
def exempt (o : Json) : Bool :=
  let t := strField o "entityType"
  ["soleProprietor", "generalPartnership", "sole_proprietor", "general_partnership"].contains t ||
    (t == "FONCE" && intField o "passiveOrFarmIncomePct" 100 * 100 ≥ 6667)

/-- § 67-4-2109(b): $4,500 per qualified job when the investment is at least $500,000 and the jobs reach the tier
minimum (25 in tiers 1-2, 20 in tier 3, 10 in tier 4). -/
def jobCredit (o : Json) : Int :=
  let jobs := pos (intField o "newQualifiedJobs")
  let tier := intField o "jtcTier" 1
  let minJobs : Int := if tier ≥ 4 then 10 else if tier == 3 then 20 else 25
  if jobs ≥ minJobs && intField o "capitalInvestment" ≥ 500000 then 4500 * jobs else 0

def faeCharges (g : CanonGlobal) : List Charge :=
  match input g "tnFae" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let tag := s!"{g.year}"
    if exempt o then
      [flatCharge .cit "Tennessee franchise and excise taxes (not subject or exempt)" 0 (level := .state)
        (statute := s!"Tenn. Code Ann. §§ 67-4-2004 (general partnerships and sole proprietorships not taxable), 67-4-2008(a) (FONCE: 95 % family owned, 66.67 % passive investment income or farming); {tag}")]
    else
    let ex := exciseTax (exciseBase o)
    let fr := if has o "netWorth" || has o "apportionedNetWorth" then
      franchiseTax (if has o "netWorth" then apportion o (intField o "netWorth") else intField o "apportionedNetWorth")
      else 100
    let combined := ex + fr
    let imc := min (divR .halfUp (combined * 50) 100) (divR .halfUp (pos (intField o "industrialMachineryPurchases")) 100)
    let jtc := min (divR .halfUp (combined * 50) 100) (jobCredit o)
    let cr := min combined (imc + jtc)
    [charge .cit "Tennessee excise tax" (apportion o (intField o "netEarnings")) (fun _ => exciseBase o) exciseTax
        (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-2007(a) (6.5 %), § 67-4-2006(c) (loss carryover), standard deduction lesser of net earnings or $50,000 (Pub. Ch. 377 (2023)), § 67-4-2012(i) (single sales factor); {tag}"),
     flatCharge .wealth "Tennessee franchise tax" fr (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-2106(a) (25 cents per $100 of apportioned net worth), § 67-4-2119 (minimum $100), property measure repealed (Pub. Ch. 950 (2024)); {tag}")]
    ++ (if cr == 0 then [] else
      [flatCharge .cit "Tennessee franchise and excise tax credits" (-cr) (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-2009(3) (industrial machinery 1 %, at most 50 % of combined liability: {imc}), § 67-4-2109(b) (job tax credit $4,500 a job, at most 50 %: {jtc}); carryforwards not modelled; {tag}")])

/-! ## Business tax (company `tnBusinessTax`) -/

/-- § 67-4-709 rates in units of 1/1,000,000 (retail, wholesale). -/
def bizRates (cls : String) : Int × Int :=
  if ["1A", "1B", "1C"].contains cls then (1000, if cls == "1A" then 250 else 375)
  else if cls == "1D" then (500, 0)
  else if cls == "1E" then (0, 3125 / 10)
  else if cls == "2" then (1500, 375)
  else if cls == "3" then (1875, 375)
  else if cls == "4" || cls == "5A" then (1000, 0)
  else if cls == "5B" then (200, 0)
  else (0, 0)

/-- Tax for one jurisdiction: none when its gross receipts are below $100,000 (§ 67-4-712(d)); otherwise the rate,
at least $22 (§ 67-4-714(a)); Classification 5A at least $450 and at most $1,500. Classification 1E wholesale is
1/32 of 1 % (0.0003125). -/
def bizTax (cls : String) (o : Json) : Int :=
  let r := pos (intField o "retailGross") + (if cls == "4" || cls == "5A" || cls == "5B" then pos (intField o "grossIncome") else 0)
  let w := pos (intField o "wholesaleGross")
  let total := r + w
  if total < 100000 then 0 else
  let (rr, wr) := bizRates cls
  let raw := if cls == "1E" then divR .halfUp (w * 3125) 10000000 + divR .halfUp (r * rr) 1000000
    else divR .halfUp (r * rr + w * wr) 1000000
  if cls == "5A" then min 1500 (max 450 raw) else max 22 raw

def bizCharges (g : CanonGlobal) : List Charge :=
  match input g "tnBusinessTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cls := strField o "classification" (strField o "businessClass")
    if (bizRates cls) == (0, 0) then [] else
    let t := bizTax cls o
    let st := s!"Tenn. Code Ann. § 67-4-709 (classification {cls}), § 67-4-712(d) (receipts below $100,000 in the jurisdiction exempt), § 67-4-714(a) (minimum $22; 5A $450 to $1,500); {g.year}"
    [flatCharge .goodsOther "Tennessee business tax (county, § 67-4-704)" t (level := .local) (statute := st)]
    ++ (if boolField o "inMunicipality" then
      [flatCharge .goodsOther "Tennessee business tax (municipal, § 67-4-705)" t (level := .local) (statute := st)] else [])

/-! ## Sales and use tax (household `tnSalesUse`) -/

def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) BP

def salesCharges (g : CanonGlobal) : List Charge :=
  match input g "tnSalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let loc := intField o "localRateBp"
    let hasLoc := has o "localRateBp"
    let st := s!"{g.year}"
    let line := fun (k name : String) (r : Int) (lr : Int) (cite : String) =>
      if !has o k then [] else
      let b := pos (intField o k)
      [charge .salesTax s!"Tennessee state sales and use tax ({name})" b id (fun x => bpOf x r) (level := .state)
         (statute := s!"Tenn. Code Ann. {cite}: {r} bp; {st}")]
      ++ (if lr == 0 then [] else
        [charge .salesTax s!"Tennessee local sales and use tax ({name})" b id (fun x => bpOf x lr) (level := .local)
         (statute := s!"Tenn. Code Ann. § 67-6-702: local rate {lr} bp; {st}")])
    let localGen := if hasLoc then loc else 0
    let zero := fun (k name cite : String) =>
      if !has o k then [] else
      [charge .salesTax s!"Tennessee sales and use tax ({name}, exempt)" (pos (intField o k)) id (fun _ => 0)
        (level := .state) (statute := s!"Tenn. Code Ann. {cite}: exempt; {st}")]
    let singles := (arr (o.getObjValD "singleArticles")).map (fun p => match p with | .num n => numToInt n | _ => 0)
    line "general" "general rate" 700 localGen "§ 67-6-202(a) (7 %)"
    ++ line "outOfStatePurchases" "use tax" 700 localGen "§ 67-6-203(a) (use tax at the sales tax rate)"
    ++ line "groceries" "food and food ingredients" 400 localGen "§ 67-6-228(a) (4 %)"
    ++ line "preparedFood" "prepared food" 700 localGen "§ 67-6-228(b) (prepared food excluded from the reduced rate)"
    ++ line "software" "computer software" 700 localGen "§ 67-6-231(a) (computer software taxable as tangible personal property)"
    ++ line "digitalProducts" "specified digital products" 700 (if hasLoc then 250 else 0) "§ 67-6-233(a) (7 %; § 67-6-702(d) standard local rate 2.5 %)"
    ++ line "aviationFuel" "aviation fuel" 425 0 "§ 67-6-217 (4.25 %)"
    ++ line "manufacturerEnergy" "industrial energy fuel for manufacturers" 150 0 "§ 67-6-206(b)(1) (1.5 %)"
    ++ zero "prescriptionDrugs" "prescription drugs" "§ 67-6-320(a)"
    ++ zero "residentialElectricity" "residential energy" "§ 67-6-334(b)"
    ++ zero "industrialMachinery" "industrial machinery" "§ 67-6-206(a)"
    ++ (if boolField o "qualifiedFarmer" then zero "farmEquipment" "farm equipment and machinery" "§ 67-6-207(a)"
        else line "farmEquipment" "farm equipment, purchaser not a qualified farmer" 700 localGen "§ 67-6-202(a)")
    ++ (singles.zipIdx.flatMap fun (p, i) =>
      let p := pos p
      [charge .salesTax s!"Tennessee state sales and use tax (single article {i + 1})" p id
         (fun x => bpOf x 700 + bpOf (min x 3200 - min x 1600) 275) (level := .state)
         (statute := s!"Tenn. Code Ann. § 67-6-202(a) (7 % of the price; state single article tax 2.75 % on the price between $1,600 and $3,200); {st}")]
      ++ (if !hasLoc then [] else
        [charge .salesTax s!"Tennessee local sales and use tax (single article {i + 1})" p (fun x => min x 1600)
         (fun x => bpOf x loc) (level := .local)
         (statute := s!"Tenn. Code Ann. § 67-6-702(a)(1): local rate {loc} bp on the first $1,600 of a single article; {st}")]))

/-! ## Realty transfer and mortgage taxes (household `tnRecordation`) -/

def recordationCharges (g : CanonGlobal) : List Charge :=
  match input g "tnRecordation" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    (if !has o "transferValue" then [] else
      [charge .transactions "Tennessee realty transfer tax" (pos (intField o "transferValue")) id
        (fun x => divR .halfUp (x * 37) 10000) (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-409(a): $0.37 per $100 of the consideration or value; {g.year}")])
    ++ (if !has o "mortgageDebt" then [] else
      [charge .transactions "Tennessee mortgage (indebtedness) tax" (pos (intField o "mortgageDebt"))
        (fun x => pos (x - 2000)) (fun x => divR .halfUp (x * 115) 100000) (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-409(b): $0.115 per $100 of indebtedness, the first $2,000 exempt; {g.year}")])

/-! ## Excises on stated quantities (`tnExcise`) -/

/-- One excise: key, name, rate in cents per unit (`perUnit` true) or in basis points of the amount, provision. -/
structure Ex where
  key : String
  name : String
  rate : Int
  perUnit : Bool
  cite : String

def excises (year : Nat) : List Ex :=
  [⟨"cigarettePacks20", "cigarette tax", 62, true, "§ 67-4-1004(a): $0.62 per pack of 20"⟩,
   ⟨"otherTobaccoWholesaleCost", "tobacco products tax", 660, false, "§ 67-4-1005: 6.6 % of the wholesale cost"⟩,
   ⟨"wineGallons", "wine gallonage tax", 121, true, "§ 57-3-302(a): $1.21 per gallon"⟩,
   ⟨"spiritsGallons", "spirits gallonage tax", 440, true, "§ 57-3-302(b): $4.40 per gallon"⟩,
   ⟨"beerBarrels", "beer barrelage tax", 429, true, "§ 57-5-201(a): $4.29 per 31-gallon barrel"⟩,
   ⟨"wholesaleBeerBarrels", "wholesale beer tax", 3560, true, "§ 57-6-103(a): $35.60 per 31-gallon barrel"⟩,
   ⟨"mixedDrinkReceipts", "liquor-by-the-drink tax", 1500, false, "§ 57-4-301(c): 15 % of the sales price"⟩,
   ⟨"newTires", "tire pre-disposal fee", 135, true, "§ 67-4-1603(a): $1.35 per new tire"⟩,
   ⟨"bottlerGrossReceipts", "bottlers gross receipts tax", 190, false, "§ 67-4-402(b): 1.9 % of gross receipts"⟩]
  ++ (if year ≤ 2025 then
   [⟨"hempCannabinoidSales", "hemp-derived cannabinoid products tax", 600, false, "§ 67-6-232: 6 % of retail sales (repealed from January 1, 2026, Pub. Ch. 526 (2025))"⟩] else [])

/-- Motor fuel per gallon in tenths of a cent: gasoline 26 + 1 + 0.4 cents; diesel 27 + 1 + 0.4 cents; CNG 21 cents
per gallon equivalent. -/
def fuels : List (String × String × Int × String) :=
  [("gasolineGallons", "gasoline tax, special privilege tax and environmental assurance fee", 274,
      "§§ 67-3-201 ($0.26), 67-3-203 ($0.01), 67-3-204 ($0.004) per gallon"),
   ("dieselGallons", "diesel tax, special privilege tax and environmental assurance fee", 284,
      "§§ 67-3-202 ($0.27), 67-3-203 ($0.01), 67-3-204 ($0.004) per gallon"),
   ("cngGallonEquivalents", "compressed natural gas tax", 210, "§ 67-3-1101: $0.21 per gallon equivalent (5.66 lbs)")]

def exciseCharges (g : CanonGlobal) : List Charge :=
  match input g "tnExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    ((excises g.year).filter (has o ·.key)).map (fun e =>
      let q := pos (intField o e.key)
      charge .excise s!"Tennessee {e.name}" q id
        (fun x => if e.perUnit then divR .halfUp (x * e.rate) 100 else divR .halfUp (x * e.rate) BP) (level := .state)
        (statute := s!"Tenn. Code Ann. {e.cite}; {g.year}"))
    ++ ((fuels.filter (fun f => has o f.1)).map fun (k, name, r, cite) =>
      let q := pos (intField o k)
      charge .excise s!"Tennessee {name}" q id (fun x => divR .halfUp (x * r) 1000) (level := .state)
        (statute := s!"Tenn. Code Ann. {cite}; {g.year}"))

def family : Family :=
  { name := "1200 Tennessee franchise, excise, business, sales, recordation and selected excise taxes (stated amounts)",
    covers := [.cit, .wealth, .goodsOther, .salesTax, .transactions, .excise],
    run := fun _ g _ => faeCharges g ++ bizCharges g ++ salesCharges g ++ recordationCharges g ++ exciseCharges g }

def families : List Family := [family]

-- hand figures from the statute
#guard exciseTax 450000 == 29250
#guard franchiseTax 0 == 100
#guard franchiseTax 4000000 == 10000
#guard exciseBase (Json.mkObj [("netEarnings", toJson (200000 : Int)), ("nolCarryforward", toJson (150000 : Int))]) == 0
#guard exciseBase (Json.mkObj [("netEarnings", toJson (1000000 : Int)), ("tnSales", toJson (1000000 : Int)), ("totalSales", toJson (5000000 : Int))]) == 150000
#guard bizTax "2" (Json.mkObj [("retailGross", toJson (500000 : Int))]) == 750
#guard bizTax "5A" (Json.mkObj [("grossIncome", toJson (400000 : Int))]) == 450
#guard bizTax "2" (Json.mkObj [("retailGross", toJson (95000 : Int))]) == 0

end UsGlobal.TennesseeTaxes
