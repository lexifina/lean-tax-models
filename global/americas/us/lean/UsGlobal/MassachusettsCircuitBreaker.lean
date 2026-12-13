import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Massachusetts senior circuit breaker credit, tax year 2026 (M.G.L. c. 62, s. 6 (k)) 

Official text read: Massachusetts Department of Revenue, "Senior Circuit Breaker Tax Credit" (mass.gov, last updated
November 27, 2026, read 4 Dec 2026 in the laptop browser; it cites TIR 26-6, Annual Update of Real Estate Tax Credit for
Certain Persons Age 65 and Older):
- "The maximum credit amount for tax year 2026 is $2,890. If the credit you're owed exceeds the amount of the total tax
  payable for the year, you'll be refunded the additional amount of the credit without interest."
- eligible: resident, "65 or older by December 31 of the tax year"; "For tax year 2026, your total Massachusetts income
  doesn't exceed: $77,000 for a single individual who is not the head of a household. $96,000 for a head of household.
  $115,000 for married couples filing a joint return"; homeowner: "The assessed valuation of the homeowner's personal
  residence as of January 1, 2026 ... cannot exceed $1,371,000"; not eligible: married filing separately.
- "you can claim a credit equal to the difference between your property tax payments and 10% of your total income";
  property tax payments = tax paid (or 25% of rent) + "50% separately stated water and sewer charges paid"; total
  income = "Massachusetts adjusted gross income + All other income excluded from Massachusetts gross income - Minus the
  personal income dependent, over age 65 and blindness exemptions" (social security, government contributory pensions
  and interest on U.S. obligations are added back).

Inputs (household, usState "MA", year 2026): `propertyTaxPaid` (principal residence, net of abatements and exemptions),
`waterSewerPaid`, `rentPaid`, `maAssessedValue` (or `homeValue`), optional `maCircuitBreakerTotalIncome` (replaces the
computed total income). Total income computed: the engine's state income (gross income less U.S. obligation interest
and the social security / Medicare deduction) + that deduction + U.S. obligation interest + social security received
+ `shortTermCapitalGains` + half of `collectiblesGains` - $700 per filer aged 65 - $1,000 per child - $2,200 per blind
filer. The credit is one refundable line.
-/
namespace UsGlobal.MassachusettsCircuitBreaker
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB3 (adultBool)

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- c. 62 s. 6 (k), tax year 2026 amounts (TIR 26-6): the credit for property tax payments `pay` and total income `ti`. -/
def credit (filing : StateEngine26.StFiling) (ti pay : Int) : Int :=
  let lim := if filing == UsGlobal.StateEngine26.StFiling.mfj then 115000 else if filing == UsGlobal.StateEngine26.StFiling.hoh then 96000 else 77000
  if ti > lim then 0 else min 2890 (pos (pay - divR .halfUp (pos ti) 10))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard credit UsGlobal.StateEngine26.StFiling.single 54300 7500 == 2070
#guard credit UsGlobal.StateEngine26.StFiling.single 39300 9000 == 2890
#guard credit UsGlobal.StateEngine26.StFiling.single 79300 10000 == 0
#guard credit UsGlobal.StateEngine26.StFiling.single 29300 5000 == 2070

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "MA" then [] else
  if !(TaxKernel.K.«propertyTaxPaid».has h || TaxKernel.K.«rentPaid».has h) then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false || TaxKernel.K.«marriedFilingSeparately».bool h false then [] else
  let married := g.household.married
  let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
  if !(filers.any (fun a => a.age ≥ 65)) then [] else
  let owner := TaxKernel.K.«propertyTaxPaid».has h
  let value := if TaxKernel.K.«maAssessedValue».has h then pos (TaxKernel.K.«maAssessedValue».int h) else pos (TaxKernel.K.«homeValue».int h)
  if owner && value > 1371000 then [] else
  match StateEngine26.engineCompute StateParams26.pMA g with
  | none => []
  | some r =>
    let ra := routedAdd g
    let interest := pos (g.household.interest + ra.interest)
    let usEx := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest
    let payDed := isum (filers.map (fun a => min 2000 (divR .halfUp (pos a.wages * 765) 10000)))
    let rawAd := match h.getObjValD TaxKernel.K.«adults».name with | .arr a => a.toList | _ => []
    let ss := isum ((rawAd.take filers.length).map (fun j => pos (TaxKernel.K.«socialSecurity».int j))) + pos (TaxKernel.K.«socialSecurity».int h)
    let gains := pos (TaxKernel.K.«shortTermCapitalGains».int h) + (pos (TaxKernel.K.«collectiblesGains».int h) - divR .down (pos (TaxKernel.K.«collectiblesGains».int h)) 2)
    let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
    let nBlind : Int := ((List.range filers.length).filter (fun i => adultBool h i "blind")).length
    let deps : Int := g.household.children.length
    let ti := if TaxKernel.K.«maCircuitBreakerTotalIncome».has h then pos (TaxKernel.K.«maCircuitBreakerTotalIncome».int h)
      else pos (r.stAgi + payDed + usEx + ss + gains - 700 * n65 - 1000 * deps - 2200 * nBlind)
    let pay := if owner then pos (TaxKernel.K.«propertyTaxPaid».int h) + divR .down (pos (TaxKernel.K.«waterSewerPaid».int h)) 2
      else divR .down (pos (TaxKernel.K.«rentPaid».int h)) 4
    let cr := credit r.filing ti pay
    if cr == 0 then [] else
    [flatCharge .pit "Massachusetts income tax: senior circuit breaker credit" (0 - cr) (level := .state) (base := pay)
      (statute := s!"M.G.L. c. 62 s. 6 (k); DOR Senior Circuit Breaker page and TIR 26-6 (tax year 2026): property tax payments {pay} ({if owner then "owner" else "25 % of rent"}) less 10 % of total income {ti} ({r.filing}; limit $77,000 / $96,000 / $115,000), at most $2,890, refundable = {cr}")]

def family : Family :=
  { name := "1326 Massachusetts senior circuit breaker credit",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MassachusettsCircuitBreaker
