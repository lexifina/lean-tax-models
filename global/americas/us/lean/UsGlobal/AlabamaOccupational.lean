import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Alabama municipal occupational license taxes on wages, 2026 (Ala. Code § 11-51-90; City of Birmingham)


Official text read: City of Birmingham, Finance Department (birminghamal.gov, read 4 Dec 2026 from the laptop route):
- "How to Become a Vendor for the Magic City Classic": "Here is an example of how to calculate OCCUPATIONAL TAX: Let's
  say you have five employees work worked in Birmingham for the month of August 2025. Those five employees made $7,500
  for the month. You would take 1% of the $7,500.00 and that is what needs to be submitted to the City of Birmingham
  ... $7,500.00 x 1% = $75".
- Tax and License Division page: the City collects, among others, the "Occupational Tax".
Ala. Code § 11-51-90 lets a municipality license trades and occupations; the rate is the city ordinance's.

Inputs (household, usState "AL", 2026): the city where the adults work, `workCity` (else `city`): "Birmingham" uses 1 %;
any other city uses the stated `occupationalTaxRatePct` (no charge without it). Wages of each adult (an adult may give
its own `workCity`). The tax is withheld from the worker's wages.
-/
namespace UsGlobal.AlabamaOccupational
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- A JSON number scaled by 10^4 (percent 1.5 -> 15000), half up. -/
def scaled4 (j : Json) (k : String) : Int :=
  match (j.getObjVal? k).toOption with
  | some (.num n) =>
    if n.exponent ≤ 4 then n.mantissa * ((10 : Int) ^ (4 - n.exponent))
    else divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - 4))
  | _ => 0

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "AL" then [] else
  let hCity := if TaxKernel.K.«workCity».has h then TaxKernel.K.«workCity».str h else TaxKernel.K.«city».str h
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    if a.wages ≤ 0 then none else
    let j := (raws[i]?).getD Json.null
    let city := if TaxKernel.K.«workCity».has j then TaxKernel.K.«workCity».str j else hCity
    let given := if TaxKernel.K.«occupationalTaxRatePct».has j then scaled4 j "occupationalTaxRatePct" else scaled4 h "occupationalTaxRatePct"
    -- rate in 1e-6 (percent x 10^4)
    let rate := if city.toLower == "birmingham" && given == 0 then 10000 else given
    if city == "" || rate ≤ 0 then none else
    let tax := divR .halfUp (pos a.wages * rate) 1000000
    some (charge .pit s!"{city} occupational tax" (pos a.wages) id (fun _ => tax) (level := .local) (event := s!"adult {i + 1}")
      (statute := s!"Ala. Code § 11-51-90; {city} occupational license tax on wages earned in the city ({if city.toLower == "birmingham" && given == 0 then "Birmingham Finance Department: 1 %" else "stated ordinance rate"}): {rate} millionths of {a.wages}; 2026"))

def family : Family :=
  { name := "1334 Alabama municipal occupational taxes",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.AlabamaOccupational
