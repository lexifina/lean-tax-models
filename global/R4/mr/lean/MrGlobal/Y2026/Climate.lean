import TaxKernel.Global2

namespace MrGlobal.Y2026
open TaxKernel TaxKernel.Global

def climateStart26 : String := "2026-01-15"

def importedMotorFuel26 (g : CanonGlobal) : List (Spend × SpendX) :=
  (consumptionX g).filter fun (spend, facts) =>
    facts.imported && spend.quantity > 0 && (spend.good == .petrol || spend.good == .diesel)

def climateApplies26 (date : String) : Bool :=
  (parseIsoDate date).isSome && date >= climateStart26 && date <= "2026-12-31"

def climateCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (importedMotorFuel26 g).filterMap fun (spend, facts) =>
    if !climateApplies26 facts.date.text then none else
    let factor := if spend.good == .petrol then 279 else 317
    some (charge .excise "Contribution-climat" spend.quantity id
      (fun quantity => divR .down (quantity * factor * 800) 100000000)
      (event := "imported fuel release") (bearer := .consumer)
      (statute := "Loi 2026-001, JO 1597 bis du 15 janvier 2026, art. 3.2.2: huit cents Ouguiya (800 MRU) par tonne de CO2 émis; Loi 2025-001, art. 3.2.4: Essence 2,79 kg éq CO2/L, Gazole 3,17 kg éq CO2/L"))

def climateNotes26 (g : CanonGlobal) : List String :=
  if (importedMotorFuel26 g).any (fun (_, facts) => !climateApplies26 facts.date.text) then
    ["Contribution-climat: the imported petrol or diesel release date must be known and on or after 15 January 2026; the applicable rate before that date is not modelled"]
  else []

end MrGlobal.Y2026
