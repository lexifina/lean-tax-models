import TaxKernel.Global2.Property
import TaxKernel.Global2.Gains

/-!
# City of Cape Town ordinary municipal property assessments

Generated only by owners/ZA/work/render_municipal.py from MUNICIPAL_LAW.json
and the owner template. Scope and required legal input facts: MUNICIPAL_SCOPE.md.
Local level: City of Cape Town, Western Cape, South Africa.
Official June2025/June2026 Budget Annexure5 sections7/9 and definitions;
Annexure6 PropertyRates items1.2,1.5,1.8,1.11,1.20,1.22.
Source hashes and verbatim English words accompany each figure in MUNICIPAL_LAW.json.
No municipal classification, rebate application, valuation or grouping adjudication.
-/

namespace ZaGlobal.MunicipalProperty
open TaxKernel TaxKernel.Global Lean

def taxName : String := "Cape Town ordinary municipal property rates"

def statute (year : Nat) : String :=
  if year == 2026 then
    "City of Cape Town2026/27 Budget(June2026), Annexure6 items1.2/1.5/1.8/1.11/1.20/1.22; RatesPolicy2026/27 sections7/9 and definitions; https://www.capetown.gov.za/media/ooxi3e04/budget-2026-27_ann06-29-finance-valuations-propertyrates.pdf ; https://www.capetown.gov.za/media/no2d0tlu/budget-2026-27_ann05.pdf ; ordinary annual assessment on declared municipal category and valuation; other relief and additional special-area rates outside scope"
  else
    "City of Cape Town2025/26 Budget(June2025), Annexure6 items1.2/1.5/1.8/1.11/1.20/1.22; RatesPolicy2025/26 sections7/9 and definitions; https://www.capetown.gov.za/media/ba4lok5r/budget2526_ann6_29-finance-valuations-property_rates.pdf ; https://www.capetown.gov.za/media/fegdssel/budget2526_ann05_ratespolicy.pdf ; ordinary annual assessment on declared municipal category and valuation; other relief and additional special-area rates outside scope"

/-- Per-rand rates, denominated in millionths, from the two labelled tariff columns. -/
def rateNum (year : Nat) (use : String) : Except String Int :=
  if year == 2026 then
    match use with
    | "residential" => pure 7010
    | "commercial" | "industrial" => pure 16910
    | "agricultural" => pure 1402
    | "vacant" => pure 14020
    | _ => .error "municipal rating category is outside the supported ordinary categories"
  else
    match use with
    | "residential" => pure 7159
    | "commercial" | "industrial" => pure 16824
    | "agricultural" => pure 1432
    | "vacant" => pure 14318
    | _ => .error "municipal rating category is outside the supported ordinary categories"

def factBool (facts : Json) (key : String) : Except String Bool :=
  match facts.getObjValAs? Bool key with
  | .ok b => pure b
  | .error _ => .error ("property.zaCapeTown." ++ key ++ " must be an explicit boolean")

def shareBp (facts : Json) (key : String) : Except String Int :=
  match facts.getObjValAs? Int key with
  | .ok n => if 0 ≤ n && n ≤ 10000 then pure n else
      .error ("property.zaCapeTown." ++ key ++ " must be between0and10000basis points")
  | .error _ => .error ("property.zaCapeTown." ++ key ++ " must be an integer basis-point share")

structure Assessment where
  value : Int
  taxable : Int
  rate : Int

/-- Legal eligibility is explicit. No inference from ownerOccupied or another value. -/
def assess (year : Nat) (g : CanonGlobal) : Except String Assessment := do
  let prop := (propObj? g.raw).getD Json.null
  let facts := (prop.getObjVal? "zaCapeTown").toOption.getD Json.null
  let zone ← match prop.getObjValAs? String "zone" with
    | .ok s => pure s
    | .error _ => .error "property.zone must explicitly name Cape Town"
  unless zone == "Cape Town" do throw "municipality is outside Cape Town"
  let use ← match prop.getObjValAs? String "use" with
    | .ok s => pure s
    | .error _ => .error "property.use must give the confirmed municipal rating category"
  let rate ← rateNum year use
  let explicitException := ["ownerRebateApplies", "mpra17ExclusionApplies", "policy20ReliefApplies"].any
    (fun k => (facts.getObjValAs? Bool k).toOption.getD false)
  if explicitException || (prop.getObjValAs? Bool "pensioner").toOption.getD false ||
      (prop.getObjValAs? Bool "indigent").toOption.getD false then
    throw "declared owner-specific relief or statutory exclusion is outside the ordinary assessment"
  let value ← match prop.getObjValAs? Int "assessedValue" with
    | .ok n => if 0 ≤ n then pure n else .error "municipal assessedValue must be nonnegative"
    | .error _ => .error "municipal assessedValue must be supplied in whole rand"
  let smallExempt ← if value ≤ 50000 then do
      let additional ← factBool facts "additionalRatesBilled"
      let services ← factBool facts "serviceChargesBilled"
      let sectional ← factBool facts "sectionalTitleUnit"
      pure (!services && !additional && !sectional)
    else pure false
  if smallExempt then return { value, taxable := 0, rate }
  let basic : Int := if use == "residential" then 15000 else 0
  let limit : Int := if year == 2026 then 8000001 else 7000001
  let extra ← if use == "residential" && value < limit then do
      let primary ← factBool facts "primaryResidence"
      if !primary then pure 0 else do
        let otherUse ← shareBp facts "nonResidentialUseBp"
        let auxiliary ← factBool facts "usedWithPrimaryResidence"
        let shortTerm ← if year == 2026 then shareBp facts "shortTermLettingRoomNightsBp" else pure 0
        if otherUse ≤ 4000 && !auxiliary && shortTerm ≤ 5000 then
          pure (if year == 2026 then 605000 else 435000)
        else pure 0
    else pure 0
  return { value, taxable := max 0 (value - basic - extra), rate }

def charges (year : Nat) (g : CanonGlobal) : List Charge :=
  match assess year g with
  | .error _ => []
  | .ok a =>
      [charge .propertyRecurrent taxName a.value (fun _ => a.taxable)
        ({ bands := [{ rateNum := a.rate }], rateDen := 1000000 } : PropRate).due
        (event := "property") (level := .local) (bearer := .entity) (statute := statute year)]

def notes (year : Nat) (g : CanonGlobal) : List String :=
  match assess year g with
  | .error why => ["4100 Cape Town ordinary municipal property rates: not computed (incomplete): " ++ why]
  | .ok _ =>
      let facts := ((propObj? g.raw).getD Json.null).getObjVal? "zaCapeTown"
      let assumptions := "Cape Town ordinary assessment accepts property.use as the municipal rating category and assessedValue as its valuation-roll value; grouping, owner-specific relief and statutory exclusions are not adjudicated. General ordinary assessment is applied unless such a claim is supplied."
      if ((facts.toOption.getD Json.null).getObjValAs? Bool "additionalRatesBilled").toOption == some false then
        [assumptions]
      else [assumptions, "4100 Cape Town additional special-area rate: not computed (incomplete); the recorded charge is ordinary municipal rates only"]

def family (year : Nat) : Family :=
  { name := taxName, covers := [.propertyRecurrent], run := fun _ g _ => charges year g }

def wrap (year : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family year]
    unsupported := fun args g => m.unsupported args g ++ notes year g }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := wrap 2025 d.base
    years := d.years.map fun m => if m.year == "2026" then wrap 2026 m else m }

/-- Policy definition of financial year:1July through30June; scoped to this family. -/
def headingPeriods (old : HeadingPeriods) : HeadingPeriods :=
  old ++ [{ key := 2025, oecd := "4100", family := some taxName,
              annualFrom := 20250701, annualTo := 20260630 },
          { key := 2026, oecd := "4100", family := some taxName,
              annualFrom := 20260701, annualTo := 20270630 }]

end ZaGlobal.MunicipalProperty
