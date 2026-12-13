import ZaGlobal.ChargeIds
import TaxKernel.Global2.Property
import TaxKernel.Global2.Gains
import TaxKernel.Keys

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

def optBool (facts : Json) (key : String) (dflt : Bool) : Except String Bool :=
  match facts.getObjVal? key with
  | .error _ | .ok .null => pure dflt
  | .ok (.bool b) => pure b
  | .ok _ => .error ("property.zaCapeTown." ++ key ++ " must be a boolean when supplied")

def optBp (facts : Json) (key : String) (dflt : Int) : Except String Int :=
  match facts.getObjVal? key with
  | .error _ | .ok .null => pure dflt
  | .ok (.num n) =>
      if n.exponent == 0 && 0 ≤ n.mantissa && n.mantissa ≤ 10000 then pure n.mantissa
      else .error ("property.zaCapeTown." ++ key ++ " must be an integer between 0 and 10000 basis points")
  | .ok _ => .error ("property.zaCapeTown." ++ key ++ " must be an integer basis-point share when supplied")

structure Assessment where
  value : Int
  taxable : Int
  rate : Int

/-- General rule on supplied property facts; policy exceptions/disqualifications take optional overrides. -/
def assess (year : Nat) (g : CanonGlobal) : Except String Assessment := do
  let prop := (propObj? g.raw).getD Json.null
  let facts := (prop.getObjVal? TaxKernel.K.«zaCapeTown».name).toOption.getD Json.null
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
      let additional ← optBool facts TaxKernel.K.«additionalRatesBilled».name false
      let services ← optBool facts TaxKernel.K.«serviceChargesBilled».name false
      let sectional ← optBool facts TaxKernel.K.«sectionalTitleUnit».name false
      pure (!services && !additional && !sectional)
    else pure false
  if smallExempt then return { value, taxable := 0, rate }
  let basic : Int := if use == "residential" then 15000 else 0
  let limit : Int := if year == 2026 then 8000001 else 7000001
  let extra ← if use == "residential" && value < limit then do
      let occDefault : Except String Bool := match readPropOwner g.raw with
        | .flag b => pure b
        | .bad v => .error ("input unreadable (\"property\".\"ownerOccupied\": " ++ v ++ ")")
        | _ => .error "input absent (\"property\".\"ownerOccupied\" or \"property\".\"zaCapeTown\".\"primaryResidence\")" 
      let primary ← match facts.getObjVal? TaxKernel.K.«primaryResidence».name with
        | .error _ | .ok .null => occDefault
        | .ok (.bool b) => pure b
        | .ok _ => .error "property.zaCapeTown.primaryResidence must be a boolean when supplied"
      if !primary then pure 0 else do
        let otherUse ← optBp facts "nonResidentialUseBp" 0
        let auxiliary ← optBool facts TaxKernel.K.«usedWithPrimaryResidence».name false
        let shortTerm ← if year == 2026 then optBp facts "shortTermLettingRoomNightsBp" 0 else pure 0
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
        (event := "property") (level := .local) (bearer := .entity) (statute := statute year)
        (chargeId := some ZaGlobal.ChargeIds.CapeTownRates)]

def notes (year : Nat) (g : CanonGlobal) : List String :=
  match assess year g with
  | .error why =>
      if propObj? g.raw == none then []
      else ["4100 Cape Town ordinary municipal property rates: not computed (grade C): " ++ why]
  | .ok _ =>
      let facts := ((propObj? g.raw).getD Json.null).getObjVal? TaxKernel.K.«zaCapeTown».name
      let assumptions := "Cape Town ordinary assessment: property.use taken as municipal rating category, assessedValue as valuation-roll market value, ownerOccupied as primary-residence status unless zaCapeTown.primaryResidence is stated; assumes no unclaimed Policy s. 7 disqualifiers (other service charges, special rating area additional rate, sectional title unit), Policy s. 9.3 disqualifiers (>40% non-residential use, >50% STL room nights in 2026/27, auxiliary unit), owner-specific rebates or MPRA s. 17 exclusions unless supplied."
      if ((facts.toOption.getD Json.null).getObjValAs? Bool "additionalRatesBilled").toOption == some true then
        [assumptions, "4100 Cape Town additional special-area rate: not computed (grade C); the recorded charge is ordinary municipal rates only"]
      else [assumptions]

def family (year : Nat) : Family :=
  { name := taxName, covers := [.propertyRecurrent], run := fun _ g _ => charges year g }

def wrap (year : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family year]
    unsupported := fun args g => m.unsupported args g ++ notes year g }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := wrap 2025 d.base
    years := d.years.map fun m => if (toString m.year) == "2026" then wrap 2026 m else m }

/-- Policy definition of financial year:1July through30June; scoped to this family. -/
def headingPeriods (old : HeadingPeriods) : HeadingPeriods :=
  old ++ [{ key := 2025, oecd := TaxKernel.Global.Oecd.propertyRecurrent, family := some taxName, familyIds := [ZaGlobal.ChargeIds.CapeTownRates],
              annualFrom := 20250701, annualTo := 20260630 },
          { key := 2026, oecd := TaxKernel.Global.Oecd.propertyRecurrent, family := some taxName, familyIds := [ZaGlobal.ChargeIds.CapeTownRates],
              annualFrom := 20260701, annualTo := 20270630 }]

end ZaGlobal.MunicipalProperty
