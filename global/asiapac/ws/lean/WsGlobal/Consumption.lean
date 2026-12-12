import WsGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Samoa 2025: value added goods and services tax (5111); excise not modelled

Source: Value Added Goods and Services Tax Act 2015, "official version of this Act as at 31 December 2018" (revision
notes 2016-2018; Ministry for Revenue copy, an archived copy 20251130151308 of
`revenue.gov.ws/wp-content/uploads/2022/08/Value-Added-Goods-and-Services-Tax-Act-2015.pdf`; `ws/law/ws_vagst2015.pdf`,
sha256 in `SHA256SUMS`).
* **s. 8 (3)**: "The rate of GST is: (a) for a taxable supply that is a zero-rated supply, zero percent; or (b) in any
  other case, 15%."
* **s. 9 (1) (b), (2)**: registration where taxable supplies in a 12 month period exceed the registration threshold;
  "The registration threshold is at least $130,000." (130 000 tala used).
* **Schedule 2 cl. 1** exempt: (a) financial services; (c) "the supply to passengers of transport services by buses and
  taxis"; (f) carriage of passengers by ships within Samoa.
* **Schedule 3 Part 1 cl. 1** zero-rated: (j) "a supply of educational services"; (k) "a supply of medical goods or
  services provided in hospitals"; (l) "a supply of water"; (o) electricity supplied under the Electric Power
  Corporation Act 1980.
The 2018 revised text is the latest official version reached; the 15 % rate is taken as in force in 2025 (grade B).
-/

namespace WsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Value added goods and services tax", standard := 1500, threshold := 130000,
    classOf := fun gd => match gd with
      | .financial | .transport => .exempt
      | .education | .health | .water | .electricity => .zero
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAGST Act 2015 s. 8 (3) (15 %), s. 9 (2) ($130,000), Schedule 2 cl. 1, Schedule 3 Part 1 cl. 1"

/-! ## Tobacco excise (5121)
Excise Tax Rate Amendment Act 2023 (No. 5) ss. 1(2), 2 and Schedule, columns 5 and 6:
from 1 July 2024 and 1 July 2025 respectively, $282.82 / $296.96 per 1000 sticks and $301.12 / $316.18 per kg. -/
private def tobaccoSelectors (sub item : String) (periods : List ExciseRule) : List ExciseRule :=
  let labels := if sub == item then [item] else [sub, item]
  [Good.other, .tobaccoOther].flatMap fun good =>
    labels.flatMap fun label => periods.map fun period => { period with good, sub := label }

private def tobaccoMassRates (sub description item : String) : List ExciseRule :=
  let product : ExciseRule := { good := .other, name := s!"Excise tax ({description})", perKgDen := 100 }
  tobaccoSelectors sub item [{ product with
       perKgNum := 30112, validFrom := "2024-07-01", validTo := "2025-07-01",
       statute := s!"Excise Tax Rate Amendment Act 2023 Schedule, {item}, column 5: $301.12 per kg from 1 July 2024" },
   { product with
       perKgNum := 31618, validFrom := "2025-07-01",
       statute := s!"Excise Tax Rate Amendment Act 2023 Schedule, {item}, column 6: $316.18 per kg from 1 July 2025" }]

private def cigaretteRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 28282, perUnitDen := 100000, validTo := "2025-07-01",
     statute := "Excise Tax Rates Act 1984 Schedule, 2402.2000, as amended by the Excise Tax Rate Amendment Act 2023 (No. 5), column 5 (1 July 2024): $282.82 per 1000" },
   { good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 29696, perUnitDen := 100000, validFrom := "2025-07-01",
     statute := "Excise Tax Rates Act 1984 Schedule, 2402.2000, as amended by the Excise Tax Rate Amendment Act 2023 (No. 5), column 6 (1 July 2025): $296.96 per 1000" }]

private def cigarRules : List ExciseRule :=
  [{ good := .other, name := "Excise tax (cigars, cheroots and cigarillos)",
     perUnitNum := 28282, perUnitDen := 100000, validFrom := "2024-07-01", validTo := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2402.1000, column 5: $282.82 per 1000 sticks from 1 July 2024" },
   { good := .other, name := "Excise tax (cigars, cheroots and cigarillos)",
     perUnitNum := 29696, perUnitDen := 100000, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2402.1000, column 6: $296.96 per 1000 sticks from 1 July 2025" }]

def exciseRules : List ExciseRule :=
  cigaretteRules ++ cigaretteRules.map (fun period => { period with good := .other, sub := "2402.2000" })
  ++ tobaccoSelectors "cigar" "2402.1000" cigarRules
  ++ tobaccoMassRates "twistOrStickTobacco" "twist or stick tobacco" "2403.1010"
  ++ tobaccoMassRates "2403.1090" "other tobacco (2403.1090)" "2403.1090"
  ++ tobaccoMassRates "chewingTobacco" "chewing tobacco" "2403.1910"
  ++ tobaccoMassRates "twistTobacco" "twist tobacco" "2403.1920"
  ++ tobaccoMassRates "rollYourOwnTobacco" "coarse shredded tobacco" "2403.1930"
  ++ tobaccoMassRates "stickTobacco" "stick tobacco" "2403.1940"
  ++ tobaccoMassRates "otherSmokingTobacco" "other smoking tobacco" "2403.1990"

private def otherCigaretteItem := "2402.9000"

private def exciseCharges (g : CanonGlobal) : List Charge :=
  let basket := (consumptionX g).map fun (spend, detail) =>
    if spend.good == .cigarettes && detail.sub == otherCigaretteItem then { spend with good := .other } else spend
  (exciseRuleCharges exciseRules { g with consumption := basket }).filter (0 < ·.due)

def families : List Family :=
  [{ name := "5111 Value Added Goods and Services Tax", covers := [.vat],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   { exciseRuleFamily "Excise tax" exciseRules with run := fun _ g _ => exciseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["WS 5111: VAGST Act 2015 (official version as at 31 December 2018)"]

def unsupportedExcise (g : CanonGlobal) : List String :=
  let classes := (TaxKernel.K.«consumption».arr g.raw).toList.filterMap fun line => Id.run do
    if TaxKernel.K.«exciseExempt».bool line then return none
    let override := TaxKernel.K.«exciseGood».str line
    let good := Good.ofString (if override.isEmpty then TaxKernel.K.«good».str line else override)
    let sub := if !override.isEmpty && good == .other && override != "other" then override else TaxKernel.K.«sub».str line
    return some (good, sub)
  (if classes.any (fun (good, sub) => sub == otherCigaretteItem && [Good.cigarettes, .other, .tobaccoOther].contains good)
    then ["5121 Excise Tax Rate Act 1984 Schedule item 51 (2402.9000): excise amount not computed for this year (grade C)"] else [])
  ++ (if classes.any (fun entry => [Good.spirits, .wine, .beer, .petrol, .diesel, .nonAlcoholic].contains entry.1)
    then ["5121 excise (Excise Tax Rates Act 1984 Schedule, as amended to 2019 and later) on alcohol, fuel and soft drinks not modelled (grade C)"] else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  unsupportedExcise g
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .transport) then ["zero-rating of medical supplies covers hospitals only (Schedule 3 cl. 1 (k)); transport exemption covers buses, taxis and domestic ships only; applied to the whole class"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1150 } == 150
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 1000 cigarettes: $282.82 to 30.6.2025, $296.96 from 1.7.2025 (the kernel rounds down to whole tala)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := "2025-06-30" } == [282]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := "2025-07-01" } == [296]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 100000000 } { date := "2025-06-30" } == [28282]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 100000000 } { date := "2025-07-01" } == [29696]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "stickTobacco", date := "2026-01-01" } == [316]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "chewingTobacco", date := "2026-01-01" } == [316]
#guard vat.embedded { good := .water, amount := 1150 } == 0
#guard vat.net { turnover := 130000, sales := [{ good := .other, net := 130000 }] } == 0

end WsGlobal.Consumption
