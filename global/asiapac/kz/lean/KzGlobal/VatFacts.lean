import KzGlobal.Pit
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National KZ VAT status and explicitly qualified supplies.
Official Russian quotes, hashes, years and conditions are in owners/KZ/FIXES.md
(2026-11-28 pre-edit VAT review). General rates:2025art42212%;2026art50316%.
Registered payers:2025art367/83/85;2026art447/99/100/101.
Qualification rules below are read only for2025 through11June; no2026 category is inferred.
-/
namespace KzGlobal.VatFacts
open TaxKernel TaxKernel.Global Lean

def co (g : CanonGlobal) : Json := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null

def mode (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (co g)
def registered (g : CanonGlobal) : Bool := mode g == s!"kzRegistered{g.year}"
def unregistered (g : CanonGlobal) : Bool := mode g == s!"kzUnregistered{g.year}"

def withinRead25 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  d == "" || (validDate d && (dateKey? d).getD 99999999 <= 20250611)

/-- A `sub` is the statutory class fact on the corresponding good, not an election.
No `sub`: retain canonical good classification. Unknown/mismatched class: unsupported. -/
def rate? (v : Vat) (g : CanonGlobal) (j : Json) (good : Good) : Option Int :=
  let sub := TaxKernel.K.«sub».str j
  if sub == "" || !sub.startsWith "kz" then some (v.rateOf good) else
  if (sub == "kzOrdinaryDomestic" && good == .other) ||
      (sub == "kzOrdinaryDomesticFood" && good == .food) then some v.standard else
  if g.year != 2025 || !withinRead25 g then none else
  if (sub == "kzResidentialBuildingOnly" && good == .rent) ||
      (sub == "kzLicensedSupplementaryEducation" && good == .education) ||
      (sub == "kzLicensedMedicalCare" && good == .health) ||
      (sub == "kzQualifiedMedicalProduct" && good == .medicines) then some 0 else
  if ((sub == "kzCommercialPremises" || sub == "kzPaidParkingLand") && good == .rent) ||
      (sub == "kzUnlicensedCommercialTraining" && good == .education) ||
      (sub == "kzNonMedicalWellness" && good == .health) then some v.standard else none

def basketRates (v : Vat) (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => rate? v g (raw[i]?.getD Json.null) s.good

def salesRates (v : Vat) (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (co g)
  g.company.sales.zipIdx.map fun (s,i) => rate? v g (raw[i]?.getD Json.null) s.good

def statusRead (g : CanonGlobal) : Bool := g.year != 2025 || withinRead25 g

def unregisteredSupported (v : Vat) (g : CanonGlobal) : Bool :=
  let j := co g
  let cur := TaxKernel.K.«vatCurrentCalendarTaxableTurnover».int j (-1)
  TaxKernel.K.«vatOrdinaryCorporation».bool j && TaxKernel.K.«vatNoPriorRegistrationLiability».bool j &&
  TaxKernel.K.«vatNoVoluntaryRegistration».bool j && cur >= 0 && cur <= v.threshold

def statusSupported (v : Vat) (g : CanonGlobal) : Bool :=
  statusRead g && TaxKernel.K.«vatDomesticResident».bool (co g) true && g.company.inputs.isEmpty &&
  !(g.company.sales.any (·.exported)) &&
  ((registered g && (salesRates v g).all Option.isSome) ||
   (unregistered g && unregisteredSupported v g))

def basket (v : Vat) (g : CanonGlobal) (statute : String) : List Charge :=
  let rates := basketRates v g
  if rates.any Option.isNone then [] else
  [charge .vat v.name (isum (g.consumption.map (·.amount))) id
    (fun _ => isum ((g.consumption.zip rates).map fun (s,r) =>
      divR .down (pos s.amount * r.getD 0) (BP + r.getD 0)))
    (eventTag := some .basket) (bearer := .consumer)
    (statute := statute ++ "; explicit sub qualification:2025arts394(29),(33),(35),396; ordinary rates2025art422/2026art503")]

def business (v : Vat) (g : CanonGlobal) (statute : String) : List Charge :=
  if mode g == "" then [v.businessCharge g.company statute] else
  if !statusSupported v g then [] else
  [charge .vat v.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if unregistered g then 0 else
      isum ((g.company.sales.zip (salesRates v g)).map fun (s,r) =>
        divR .down (pos s.net * r.getD 0) BP))
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := statute ++ "; continuing registered status:2025arts367/83/85,2026arts447/99/100/101; no turnover-only cancellation; input credits/exports outside supported status profile")]

def notes (v : Vat) (g : CanonGlobal) : List String :=
  (if (basketRates v g).any Option.isNone then
    ["5111 basket: unknown or mismatched VAT subtype, or2025 qualification beyond11June/2026 category unread; no substitute rate"] else []) ++
  (if g.entity == .company && mode g != "" && !statusSupported v g then
    ["5111 supplies: VAT status/year, domestic-resident profile, subtype or input/export facts unsupported; unregistered above-threshold timing is not inferred; no substitute rate"] else [])
end KzGlobal.VatFacts
