import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tennessee: franchise and excise, business tax, sales and use, recordation and selected excises on stated amounts
(usb3b, 30 Nov 2026)

Official text read (tn.gov refuses direct requests from our hosts; each read through its an archived copy of the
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
def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

/-! ## Franchise and excise taxes (company `tnFae`) -/

/-- § 67-4-2012(i): for tax years ending on or after December 31, 2025, the sales factor only. Applied when both
`tnSales` and `totalSales` are stated; otherwise the stated amounts are taken as already apportioned. -/
def apportion (o : Json) (x : Int) : Int :=
  if TaxKernel.K.«tnSales».has o && TaxKernel.K.«totalSales».has o && TaxKernel.K.«totalSales».int o > 0 then
    divR .halfUp (x * pos (TaxKernel.K.«tnSales».int o)) (TaxKernel.K.«totalSales».int o)
  else x

/-- Excise tax base: apportioned net earnings less the loss carryover (§ 67-4-2006(c), 15 years), then the standard
deduction of the lesser of the net earnings and $50,000 (Public Chapter 377 (2023); it cannot create a loss). -/
def exciseBase (o : Json) : Int :=
  let ne := apportion o (TaxKernel.K.«netEarnings».int o)
  let afterLoss := ne - min (pos (TaxKernel.K.«nolCarryforward».int o)) (pos ne)
  pos (afterLoss - min 50000 (pos afterLoss))

/-- § 67-4-2007(a): 6.5 percent. -/
def exciseTax (base : Int) : Int := divR .halfUp (pos base * 650) BP

/-- § 67-4-2106(a): 25 cents per $100 of net worth; § 67-4-2119: at least $100. -/
def franchiseTax (netWorth : Int) : Int := max 100 (divR .halfUp (pos netWorth * 25) BP)

/-- Not subject: general partnerships and sole proprietors (no limited liability); FONCE exempt (§ 67-4-2008(a)):
`entityType` "FONCE" states the entity form and family ownership; the activity test is checked on
`passiveOrFarmIncomePct` (at least 66.67 %). -/
def exempt (o : Json) : Bool :=
  let t := TaxKernel.K.«entityType».str o
  ["soleProprietor", "generalPartnership", "sole_proprietor", "general_partnership"].contains t ||
    (t == "FONCE" && TaxKernel.K.«passiveOrFarmIncomePct».int o 100 * 100 ≥ 6667)

/-- § 67-4-2109(b): $4,500 per qualified job when the investment is at least $500,000 and the jobs reach the tier
minimum (25 in tiers 1-2, 20 in tier 3, 10 in tier 4). -/
def jobCredit (o : Json) : Int :=
  let jobs := pos (TaxKernel.K.«newQualifiedJobs».int o)
  let tier := TaxKernel.K.«jtcTier».int o 1
  let minJobs : Int := if tier ≥ 4 then 10 else if tier == 3 then 20 else 25
  if jobs ≥ minJobs && TaxKernel.K.«capitalInvestment».int o ≥ 500000 then 4500 * jobs else 0

def faeCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnFae» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let tag := s!"{g.year}"
    if exempt o then
      [flatCharge .cit "Tennessee franchise and excise taxes (not subject or exempt)" 0 (level := .state)
        (statute := s!"Tenn. Code Ann. §§ 67-4-2004 (general partnerships and sole proprietorships not taxable), 67-4-2008(a) (FONCE: 95 % family owned, 66.67 % passive investment income or farming); {tag}")]
    else
    let ex := exciseTax (exciseBase o)
    let fr := if TaxKernel.K.«netWorth».has o || TaxKernel.K.«apportionedNetWorth».has o then
      franchiseTax (if TaxKernel.K.«netWorth».has o then apportion o (TaxKernel.K.«netWorth».int o) else TaxKernel.K.«apportionedNetWorth».int o)
      else 100
    let combined := ex + fr
    let imc := min (divR .halfUp (combined * 50) 100) (divR .halfUp (pos (TaxKernel.K.«industrialMachineryPurchases».int o)) 100)
    let jtc := min (divR .halfUp (combined * 50) 100) (jobCredit o)
    let cr := min combined (imc + jtc)
    [charge .cit "Tennessee excise tax" (apportion o (TaxKernel.K.«netEarnings».int o)) (fun _ => exciseBase o) exciseTax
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
  let r := pos (TaxKernel.K.«retailGross».int o) + (if cls == "4" || cls == "5A" || cls == "5B" then pos (TaxKernel.K.«grossIncome».int o) else 0)
  let w := pos (TaxKernel.K.«wholesaleGross».int o)
  let total := r + w
  if total < 100000 then 0 else
  let (rr, wr) := bizRates cls
  let raw := if cls == "1E" then divR .halfUp (w * 3125) 10000000 + divR .halfUp (r * rr) 1000000
    else divR .halfUp (r * rr + w * wr) 1000000
  if cls == "5A" then min 1500 (max 450 raw) else max 22 raw

def bizCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnBusinessTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cls := TaxKernel.K.«classification».str o (TaxKernel.K.«businessClass».str o)
    if (bizRates cls) == (0, 0) then [] else
    let t := bizTax cls o
    let st := s!"Tenn. Code Ann. § 67-4-709 (classification {cls}), § 67-4-712(d) (receipts below $100,000 in the jurisdiction exempt), § 67-4-714(a) (minimum $22; 5A $450 to $1,500); {g.year}"
    [flatCharge .goodsOther "Tennessee business tax (county, § 67-4-704)" t (level := .local) (statute := st)]
    ++ (if TaxKernel.K.«inMunicipality».bool o then
      [flatCharge .goodsOther "Tennessee business tax (municipal, § 67-4-705)" t (level := .local) (statute := st)] else [])

/-! ## Sales and use tax (household `tnSalesUse`) -/

def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) BP

def salesCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnSalesUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let loc := TaxKernel.K.«localRateBp».int o
    let hasLoc := TaxKernel.K.«localRateBp».has o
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
    let singles := (arr (o.getObjValD TaxKernel.K.«singleArticles».name)).map (fun p => match p with | .num n => numToInt n | _ => 0)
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
    ++ (if TaxKernel.K.«qualifiedFarmer».bool o then zero "farmEquipment" "farm equipment and machinery" "§ 67-6-207(a)"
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
  match input g TaxKernel.K.«tnRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    (if !TaxKernel.K.«transferValue».has o then [] else
      [charge .transactions "Tennessee realty transfer tax" (pos (TaxKernel.K.«transferValue».int o)) id
        (fun x => divR .halfUp (x * 37) 10000) (level := .state)
        (statute := s!"Tenn. Code Ann. § 67-4-409(a): $0.37 per $100 of the consideration or value; {g.year}")])
    ++ (if !TaxKernel.K.«mortgageDebt».has o then [] else
      [charge .transactions "Tennessee mortgage (indebtedness) tax" (pos (TaxKernel.K.«mortgageDebt».int o))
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
  match input g TaxKernel.K.«tnExcise» with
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


/-! ## Property tax valuation, relief and freeze (2026)

Verified against official Tennessee Comptroller of the Treasury publications (fetched 2026-12-04):
- Greenbelt Handbook (Revised May 2025, sha256 `2a9d45909929...`): Tenn. Code Ann. §§ 67-5-1003(3) (3,000-acre cap per
  person per county), 67-5-1004(1)(A)/(3)/(7) and 67-5-1005 to 67-5-1007 (minimum 15 acres agricultural/forest, 3 acres
  open space; present-use valuation), 67-5-1008(d)(1) (rollback taxes: 3 preceding years agricultural/forest, 5 years
  open space, 10 years cancelled open-space easement). Farm/residential assessment ratio 25% (Tenn. Const. Art. II,
  § 28; Tenn. Code Ann. § 67-5-801).
- Property Tax Relief Brochure (2026 edition, sha256 `605986c2a5ec...`) and Tenn. Code Ann. §§ 67-5-702 to 67-5-704:
  Tax Year 2026 elderly (age 65+ on or before 12/31/2026) and disabled homeowners, maximum 2025 annual income from all
  sources $38,470, maximum full market value on which relief is calculated $33,600 (25% assessed = $8,400); disabled
  veterans and qualifying surviving spouses (§ 67-5-704), no income cap, maximum full market value $175,000 (25% assessed
  = $43,750).
- Property Tax Freeze Act, Tenn. Code Ann. § 67-5-705, and 2026 All Income Limits by County/City
  (`TaxFreezeIncomeLimitsList2026.pdf`, sha256 `93c12883b58f...`): age 65+ principal residence in an adopting county or
  municipality; Tax Year 2026 Davidson County (019) local-option income limit $63,470 (statutory base minimum $38,470).
  Metro Nashville/Davidson FY 2026-2027 property tax rates (BL2026-1378 §§ 1-2): GSD $2.782/$100, USD $2.814/$100.

Guarded strictly to `g.year == 2026` and skips assets handled by `States.tnMetroKnown` (`has j "assessmentValue"`
without Greenbelt/relief/freeze keys) so existing 2025/2026 Davidson rows are untouched.
-/

private def tnBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

/-- Local property tax rate as `(numerator, denominator, label)` applied to 25% assessed value.
Returns `none` when neither a known Davidson district nor an explicit rate is supplied (Tennessee has no statewide
property tax rate, Tenn. Code Ann. § 67-5-510). -/
def tnPropRate (j : Json) : Option (Int × Int × String) :=
  if TaxKernel.K.«taxRatePer100000».has j && TaxKernel.K.«taxRatePer100000».int j > 0 then
    some (TaxKernel.K.«taxRatePer100000».int j, 100000, "supplied local rate per $100")
  else if TaxKernel.K.«taxRateBp».has j && TaxKernel.K.«taxRateBp».int j > 0 then
    some (TaxKernel.K.«taxRateBp».int j, BP, "supplied local taxRateBp")
  else if TaxKernel.K.«millage».has j && TaxKernel.K.«millage».int j > 0 then
    some (TaxKernel.K.«millage».int j, 1000, "supplied local millage")
  else
    let reg := TaxKernel.K.«region».str j
    if reg == "TN-Davidson-USD" then
      some (2814, 100000, "Metro Davidson USD $2.814/$100 (BL2026-1378 §§ 1-2)")
    else if reg == "TN-Davidson-GSD" then
      some (2782, 100000, "Metro Davidson GSD $2.782/$100 (BL2026-1378 §§ 1-2)")
    else none

/-- Household prior-year / total income from all sources for §§ 67-5-702, -703, -705 eligibility. -/
def tnPropIncome (g : CanonGlobal) : Int :=
  let h := g.household.raw
  if TaxKernel.K.«priorYearIncome».has h then pos (TaxKernel.K.«priorYearIncome».int h)
  else
    let base := if g.household.gross > 0 then g.household.gross else pos (TaxKernel.K.«wages».int h)
    base + pos (TaxKernel.K.«socialSecurity».int h) + pos (TaxKernel.K.«otherIncome».int h)

/-- Oldest adult age in the household (supports both `adults[].age` and top-level household `age`). -/
def tnMaxAge (g : CanonGlobal) : Int :=
  let aMax := g.household.adults.foldl (fun acc a => max acc (a.age : Int)) 0
  max aMax (TaxKernel.K.«age».int g.household.raw)

/-- 2026 Greenbelt present-use tax and optional rollback recapture for a qualifying Tennessee tract.
Returns `(useTax, marketTax, rollbackTax, rollbackYears, qualified)`. -/
def tnGreenbeltCalc (j : Json) (rNum rDen : Int) : Int × Int × Int × Nat × Bool :=
  let mv := pos (TaxKernel.K.«value».int j)
  let acres := pos (TaxKernel.K.«acres».int j)
  let gbKind := TaxKernel.K.«greenbeltKind».str j "agricultural"
  let minAcres : Int := if gbKind == "openSpace" then 3 else 15
  let qualified := acres ≥ minAcres && mv > 0
  let assessedMkt := divR .halfUp (mv * 25) 100
  let mktTax := divR .halfUp (assessedMkt * rNum) rDen
  if !qualified then (mktTax, mktTax, 0, 0, false) else
    let qualAcres := min acres 3000
    let excessAcres := acres - qualAcres
    let excessMv := if acres > 0 && excessAcres > 0 then divR .halfUp (mv * excessAcres) acres else 0
    let qualUseVal :=
      if TaxKernel.K.«useValue».has j then
        let uv := pos (TaxKernel.K.«useValue».int j)
        if acres > 3000 then divR .halfUp (uv * 3000) acres else uv
      else if TaxKernel.K.«useValuePerAcre».has j then
        pos (TaxKernel.K.«useValuePerAcre».int j) * qualAcres
      else mv - excessMv
    let effVal := min mv (qualUseVal + excessMv)
    let assessedUse := divR .halfUp (effVal * 25) 100
    let useTax := divR .halfUp (assessedUse * rNum) rDen
    let rbYears : Nat :=
      if tnBool j "openSpaceEasementCancelled" then 10
      else if gbKind == "openSpace" then 5
      else 3
    let rbTax := if tnBool j "rollback" then (rbYears : Int) * pos (mktTax - useTax) else 0
    (useTax, mktTax, rbTax, rbYears, true)

/-- 2026 Property Tax Relief reimbursement (§§ 67-5-702 to -704) on up to $33,600 MV (elderly/disabled, income ≤ $38,470)
or $175,000 MV (disabled veteran/surviving spouse, no income cap). -/
def tnReliefCredit (mv rNum rDen grossTax hhIncome age : Int) (disabled disabledVet primaryRes : Bool) : Int :=
  if !primaryRes || mv ≤ 0 || grossTax ≤ 0 then 0
  else if disabledVet then
    let capAssessed := divR .halfUp (min mv 175000 * 25) 100
    min grossTax (divR .halfUp (capAssessed * rNum) rDen)
  else if (age ≥ 65 || disabled) && hhIncome ≤ 38470 then
    let capAssessed := divR .halfUp (min mv 33600 * 25) 100
    min grossTax (divR .halfUp (capAssessed * rNum) rDen)
  else 0

/-- 2026 Local-option Senior Property Tax Freeze credit (§ 67-5-705): caps tax at `baseTax` for age 65+ principal
residence within the county's 2026 income limit ($63,470 Davidson County local option; $38,470 statutory minimum). -/
def tnFreezeCredit (j : Json) (grossTax hhIncome age : Int) (primaryRes : Bool) : Int :=
  if !primaryRes || age < 65 || !TaxKernel.K.«baseTax».has j then 0 else
  let reg := TaxKernel.K.«region».str j
  let lim : Int :=
    if TaxKernel.K.«freezeIncomeLimit».has j && TaxKernel.K.«freezeIncomeLimit».int j > 0 then TaxKernel.K.«freezeIncomeLimit».int j
    else if reg == "TN-Davidson-GSD" || reg == "TN-Davidson-USD" then 63470
    else 38470
  if hhIncome ≤ lim then pos (grossTax - pos (TaxKernel.K.«baseTax».int j)) else 0

def tnPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let topA := arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  let hhA := arr (g.household.raw.getObjValD TaxKernel.K.«assets».name)
  let assets := if topA.isEmpty then hhA else topA
  let hhIncome := tnPropIncome g
  let age := tnMaxAge g
  let hhDisabled := tnBool g.household.raw "disabled"
  let hhVet := tnBool g.household.raw "disabledVeteran"
  assets.flatMap fun j =>
    let st := TaxKernel.K.«propertyState».str j (TaxKernel.K.«usState».str g.household.raw)
    let isReal := TaxKernel.K.«kind».str j == "realEstate" || tnBool j "greenbelt"
    if st != "TN" || !isReal then [] else
    let hasSpecial := tnBool j "greenbelt" || tnBool j "rollback" || TaxKernel.K.«baseTax».has j ||
      tnBool j "taxFreeze" || tnBool j "taxRelief" || tnBool j "disabled" || tnBool j "disabledVeteran"
    -- Never interfere with States.tnMetroKnown (assessmentValue without special property relief/freeze/greenbelt keys).
    if TaxKernel.K.«assessmentValue».has j && !hasSpecial then [] else
    match tnPropRate j with
    | none => []
    | some (rNum, rDen, rateLabel) =>
      if tnBool j "greenbelt" || tnBool j "rollback" then
        let (useTax, mktTax, rbTax, rbYears, qual) := tnGreenbeltCalc j rNum rDen
        let mv := pos (TaxKernel.K.«value».int j)
        let ev := s!"TN Greenbelt asset {TaxKernel.K.«id».str j "1"}"
        if tnBool j "rollback" && qual then
          [charge .propertyRecurrent "Tennessee Greenbelt rollback tax" (pos (mktTax - useTax)) id
            (fun _ => rbTax) (event := ev) (level := .local)
            (statute := s!"Tenn. Code Ann. §§ 67-5-1005 to 67-5-1008(d)(1) (2026): Greenbelt disqualification rollback ({rbYears} years × market-minus-use tax; {rateLabel})")]
        else if qual then
          [charge .propertyRecurrent "Tennessee Greenbelt present-use property tax" mv id
            (fun _ => useTax) (event := ev) (level := .local)
            (statute := s!"Tenn. Code Ann. §§ 67-5-1003(3), 67-5-1004, 67-5-1005 to 67-5-1007 (2026): Greenbelt present-use valuation at 25% farm assessment ratio, 3,000-acre cap ({rateLabel})")]
        else []
      else
        let mv := pos (TaxKernel.K.«value».int j)
        if mv ≤ 0 then [] else
        let primaryRes := tnBool j "primaryResidence" true
        let disabled := hhDisabled || tnBool j "disabled"
        let vet := hhVet || tnBool j "disabledVeteran"
        let assessed := divR .halfUp (mv * 25) 100
        let grossTax := divR .halfUp (assessed * rNum) rDen
        let freezeCr := tnFreezeCredit j grossTax hhIncome age primaryRes
        let afterFreeze := pos (grossTax - freezeCr)
        let reliefCr := tnReliefCredit mv rNum rDen afterFreeze hhIncome age disabled vet primaryRes
        if freezeCr == 0 && reliefCr == 0 && !tnBool j "taxRelief" && !tnBool j "taxFreeze" then [] else
        let ev := s!"TN residential property {TaxKernel.K.«id».str j "1"}"
        let baseCharge :=
          if TaxKernel.K.«assessmentValue».has j then []
          else [charge .propertyRecurrent "Tennessee residential property tax" mv (fun _ => assessed)
            (fun _ => grossTax) (event := ev) (level := .local)
            (statute := s!"Tenn. Const. Art. II, § 28; Tenn. Code Ann. § 67-5-801 (2026): 25% residential assessment ratio ({rateLabel})")]
        let freezeCharge :=
          if freezeCr > 0 then
            [charge .propertyRecurrent "Tennessee senior property tax freeze credit" grossTax id
              (fun _ => -freezeCr) (event := ev) (level := .local)
              (statute := "Tenn. Code Ann. § 67-5-705 (2026): local-option senior (65+) property tax freeze (2026 income limit $63,470 Davidson County local option / $38,470 statutory base)")]
          else []
        let reliefCharge :=
          if reliefCr > 0 then
            [charge .propertyRecurrent "Tennessee property tax relief (elderly/disabled/veteran)" mv id
              (fun _ => -reliefCr) (event := ev) (level := .state)
              (statute := "Tenn. Code Ann. §§ 67-5-702, 67-5-703, 67-5-704 (2026): homeowner property tax relief reimbursement ($38,470 max 2025 income and $33,600 max MV for age 65+/disabled; $175,000 max MV for disabled veteran)")]
          else []
        baseCharge ++ freezeCharge ++ reliefCharge

def tnPropertyFamily : Family :=
  { name := "4100 Tennessee property tax Greenbelt valuation/rollback, elderly/disabled relief, and senior tax freeze (2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => tnPropertyCharges g }

-- 2026 hand-checked property guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tnGreenbeltCalc (Json.mkObj [("acres", toJson (50 : Int)), ("value", toJson (500000 : Int)), ("useValue", toJson (100000 : Int))]) 2782 100000).1 == 696
#guard (tnGreenbeltCalc (Json.mkObj [("acres", toJson (50 : Int)), ("value", toJson (500000 : Int)), ("useValue", toJson (100000 : Int)), ("rollback", toJson true)]) 2782 100000).2.2.1 == 8346
#guard tnReliefCredit 250000 2782 100000 1739 28000 70 false false true == 234
#guard tnReliefCredit 250000 2782 100000 1739 40000 70 false false true == 0
#guard tnFreezeCredit (Json.mkObj [("region", toJson "TN-Davidson-GSD"), ("baseTax", toJson (2000 : Int))]) 2434 50000 68 true == 434
#guard tnFreezeCredit (Json.mkObj [("region", toJson "TN-Davidson-GSD"), ("baseTax", toJson (2000 : Int))]) 2434 65000 68 true == 0

/-! ## County motor vehicle privilege (wheel) tax (Tenn. Code Ann. § 5-8-102, 2026)

Official source fetched 2026-12-04:
- Metro Government of Nashville and Davidson County Clerk, Vehicle Registration Fees
  (`https://www.nashville.gov/departments/county-clerk/motor-vehicle-services/fees`, "© 2026 Official website of
  Metro Nashville & Davidson County", sha256 `7a4348c099e6b4083258b4d760d68b03775b53bcffc93b54d70431d285d99f39`):
  - Private Passenger Vehicles: "Metro Vehicle Regulatory Fee (Wheel Tax) $55.00"
  - Motorcycles: "Metro Vehicle Regulatory Fee (Wheel Tax) $55.00"
  - Commercial Vehicles: "Metro Vehicle Regulatory Fee (Wheel Tax) $66.00"

Conditions (Tenn. Code Ann. § 5-8-102): county-adopted flat annual privilege tax per registered vehicle; rate varies
by adopting county (Davidson County 2026 rates modelled above; other counties require an explicit `wheelTaxRate` in
USD per vehicle; military/disabled exemptions not modelled). Guarded strictly to `g.year == 2026` and explicit
`registeredVehicles > 0` so existing rows without `registeredVehicles` are unchanged.
-/

private def tnWheelObj (g : CanonGlobal) : Json :=
  match input g TaxKernel.K.«tnWheelTax» with
  | some o => o
  | none =>
    if TaxKernel.K.«registeredVehicles».has g.household.raw then g.household.raw
    else g.raw

def tnWheelTaxRate (o : Json) : Option (Int × String) :=
  if TaxKernel.K.«wheelTaxRate».has o && TaxKernel.K.«wheelTaxRate».int o > 0 then
    some (TaxKernel.K.«wheelTaxRate».int o, "stated county wheel tax rate")
  else
    let cty := (TaxKernel.K.«county».str o).toLower
    if cty == "davidson" || cty == "davidson county" || cty == "nashville" || cty == "metro nashville" then
      let vc := (TaxKernel.K.«vehicleClass».str o).toLower
      let isComm := tnBool o "commercial" || vc == "commercial" || vc == "commercial_freight"
      if isComm then some (66, "Davidson County commercial wheel tax ($66/vehicle)")
      else some (55, "Davidson County passenger/motorcycle wheel tax ($55/vehicle)")
    else none

def tnWheelTaxCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := tnWheelObj g
  let st :=
    let s1 := TaxKernel.K.«usState».str o
    if s1 != "" then s1
    else
      let s2 := TaxKernel.K.«usState».str g.household.raw
      if s2 != "" then s2 else TaxKernel.K.«usState».str g.raw
  if st != "TN" && !TaxKernel.K.«tnWheelTax».has g.household.raw && !TaxKernel.K.«tnWheelTax».has g.raw then [] else
  let n := pos (TaxKernel.K.«registeredVehicles».int o)
  if n ≤ 0 then [] else
  match tnWheelTaxRate o with
  | none => []
  | some (rate, label) =>
    [charge .other "Tennessee county motor vehicle privilege (wheel) tax" n id (fun cnt => cnt * rate)
      (level := .local)
      (statute := s!"Tenn. Code Ann. § 5-8-102 (2026): {label}; Metro Nashville/Davidson County Clerk Vehicle Registration Fees (2026)")]

def tnWheelTaxFamily : Family :=
  { name := "4200 Tennessee county motor vehicle privilege (wheel) tax (2026)",
    covers := [.other],
    run := fun _ g _ => tnWheelTaxCharges g }

-- 2026 hand-checked wheel tax guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tnWheelTaxRate (Json.mkObj [("county", toJson "Davidson")])).map Prod.fst == some 55
#guard (tnWheelTaxRate (Json.mkObj [("county", toJson "Davidson"), ("vehicleClass", toJson "commercial")])).map Prod.fst == some 66
#guard (tnWheelTaxRate (Json.mkObj [("county", toJson "Knox"), ("wheelTaxRate", toJson (36 : Int))])).map Prod.fst == some 36
#guard (tnWheelTaxRate (Json.mkObj [("county", toJson "Unknown")])).isNone

def families : List Family := [family, tnPropertyFamily, tnWheelTaxFamily]

-- hand figures from the statute
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exciseTax 450000 == 29250
#guard franchiseTax 0 == 100
#guard franchiseTax 4000000 == 10000
#guard exciseBase (Json.mkObj [("netEarnings", toJson (200000 : Int)), ("nolCarryforward", toJson (150000 : Int))]) == 0
#guard exciseBase (Json.mkObj [("netEarnings", toJson (1000000 : Int)), ("tnSales", toJson (1000000 : Int)), ("totalSales", toJson (5000000 : Int))]) == 150000
#guard bizTax "2" (Json.mkObj [("retailGross", toJson (500000 : Int))]) == 750
#guard bizTax "5A" (Json.mkObj [("grossIncome", toJson (400000 : Int))]) == 450
#guard bizTax "2" (Json.mkObj [("retailGross", toJson (95000 : Int))]) == 0

end UsGlobal.TennesseeTaxes
