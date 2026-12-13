import MaGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead
import MaGlobal.FamilyIds

/-! # Morocco 2026: dated VAT classes (5111) and TIC on cigarettes (5121)

Dahir portant loi 1-77-340 art. 9 tableau G (cigarettes) as scheduled by LF 76-21 (2022; BO 7049 bis), **fifth-year row,
from 1 January 2026**: 550 DH per 1000 cigarettes + 56,5 % of the retail price net of TVA and of the specific TIC, minimum
953,0 DH per 1000 (2025, fourth year: 400 + 61 %, 900,9). With `P` the price net of TVA and `q` sticks:
TIC = max (0,55 q + 0,565 (P − 0,55 q), 0,953 q) = max (0,23925 q + 0,565 P, 0,953 q). Tableau L (sugared drinks) is the
2025 rule (LF 50-25 does not amend it; reviewer M3, B). -/

namespace MaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common MaGlobal

/-- Tableau G, fifth year: `0,55 q + 0,565 (P − 0,55 q)` as `0,23925 q + 0,565 P` (`P` net of TVA), minimum 0,953 q. -/
def ticCigarettes26 : ExciseRule :=
  { ticCigarettes with
    perUnitNum := 23925, perUnitDen := 100000, adValoremBp := 5650, minNum := 953, minDen := 1000,
    statute := "Dahir 1-77-340 art. 9 tableau G (LF 76-21, 5th year, 1/1/2026): 550 DH/1000 + 56,5 % of the price net of TVA and specific TIC, minimum 953,0 DH/1000" }

/-- The statute's form, for the guards. -/
def ticStatute26 (netPrice q : Int) : Int :=
  max (divR .down (550 * q) 1000 + divR .down (5650 * (netPrice - divR .down (550 * q) 1000)) BP) (divR .down (953 * q) 1000)

/-- CGI art. 247-XXXXI B/C/E/F/G: the rates expressly scheduled for 2026.
The subtype is an asserted legal classification; an unclassified electricity or transport line has no rate here. -/
def maRate26 (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .electricity, "maOrdinaryElectricity" => some 2000
  | .electricity, "maElectricityMeterRental" => some 2000
  | .electricity, "maRenewableProducerSale" => some 1000
  | .transport, "maDomesticUrbanRoadTransport" => some 1000
  | .transport, "maDomesticRailTransport" => some 2000
  | .food, "maRefinedSugarArticle247" => some 1000
  | .food, "maPasta" => none -- 2026 art. 91-I-A-1 exempts only the stated short, uncooked, unfilled pasta
  | .food, "maShortUncookedUnfilledPastaArticle91" => some 0
  | .food, "maOtherPastaArticle99" => some 1000
  | _, _ => maRate good sub -- other explicitly typed 2025 classes continue under 2026 arts. 91/92/99

def maDate26 (date : String) : Bool :=
  match date.splitOn "-" with
  | ["2026", ms, ds] => maDate ("2025-" ++ ms ++ "-" ++ ds)
  | _ => false

def maDue26 (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !maDate26 date || value < 0 then none else do
    let bp ← maRate26 good (TaxKernel.K.«sub».str raw)
    some (divR .down (value * bp) (if inclusive then BP + bp else BP))

def maBasketAmounts26 (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    maDue26 s.good line (maLineDate line g) s.amount true

def maBasketReady26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && maDate26 (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s, x) => s.amount >= 0 && !x.imported)
  && (maBasketAmounts26 g).all (·.isSome)

def maBusinessAmounts26 (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    maDue26 s.good line (maLineDate line g) s.net false

def maBusinessReady26 (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2026 && maDate26 (TaxKernel.K.«date».str g.raw)
  && maVatRegime g == "maRegistered2026" && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (maBusinessAmounts26 g).all (·.isSome)

def maAmbiguousBasket26 (g : CanonGlobal) : Bool :=
  g.consumption.any (fun s => s.good == .electricity || s.good == .transport)

def maAmbiguousBusiness26 (g : CanonGlobal) : Bool :=
  g.company.sales.any (fun s => s.good == .electricity || s.good == .transport)

def maBasket26 (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if maBasketActive g then
    if !maBasketReady26 g then [] else
      [charge .vat tva.name (isum (g.consumption.map (·.amount))) id
        (fun _ => isum ((maBasketAmounts26 g).map (·.getD 0)))
        (eventTag := some .basket) (bearer := .consumer)
        (statute := "CGI art. 247-XXXXI B/C/E/F/G: 2026 scheduled VAT rates on asserted classes")]
  else if maAmbiguousBasket26 g then [] else
    [tva.basketCharge g.consumption "CGI arts. 91, 99: ordinary 2026 basket; electricity and transport require an asserted class"]

def maBusiness26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if maBusinessActive g then
    if !maBusinessReady26 g then [] else
      [charge .vat tva.name (isum (g.company.sales.map (·.net))) id
        (fun _ => isum ((maBusinessAmounts26 g).map (·.getD 0)))
        (eventTag := some .supplies) (bearer := .consumer)
        (statute := "CGI art. 247-XXXXI B/C/E/F/G: 2026 scheduled VAT rates on domestic registered supplies")]
  else if maAmbiguousBusiness26 g then [] else
    [tva.businessCharge g.company "CGI arts. 99, 101-104: ordinary 2026 supplies; electricity and transport require an asserted class"]

def consumptionUnsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty then [] else
    if maBasketActive g && !maBasketReady26 g then
      ["5111 VAT: 2026 qualified basket needs a 2026 date and supported class on every line; imports and missing class are unpriced"]
    else if !maBasketActive g && maAmbiguousBasket26 g then
      ["5111 VAT: 2026 electricity or transport class not given; basket unpriced"] else [])
  ++ (if g.entity != .company || g.company.sales.isEmpty then [] else
    if maBusinessActive g && !maBusinessReady26 g then
      ["5111 VAT: 2026 qualified company supplies need domestic registered status, 2026 date and supported classes; inputs and exports unpriced"]
    else if !maBusinessActive g && maAmbiguousBusiness26 g then
      ["5111 VAT: 2026 electricity or transport class not given; company supplies unpriced"] else [])

/-- The 2026 basket, company supplies and fifth-year cigarette schedule. -/
def consumption26 : Family := Family.withFamilyId (
  { consumption with
    run := fun _ g _ =>
      maBasket26 g ++ maBusiness26 g
      ++ exciseRuleCharges [ticCigarettes26] g
      ++ exciseRuleCharges ticSucre g }) MaGlobal.FamilyIds.fam5111Tva5121Tic

-- 2 000 cigarettes sold 6 000 DH (net of TVA 5 000): 2026 1 100 + 0,565 × 3 900 = 3 303,5; 2025 800 + 0,61 × 4 200 = 3 362
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 6000, quantity := 2000000 } {} == ticStatute26 5000 2000
#guard ticStatute26 5000 2000 == 3303
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 6000, quantity := 2000000 } {} == 3362
-- sold 2 000 DH: the minimum binds, 0,953 × 2 000 = 1 906 (2025: 1 801)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 2000, quantity := 2000000 } {} == 1906
#guard ticStatute26 (2000 * 10 / 12) 2000 == 1906
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 2000, quantity := 2000000 } {} == 1801
-- a dear pack: 200 cigarettes sold 1 200 DH (net 1 000): 110 + 0,565 × 890 = 612,85
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 1200, quantity := 200000 } {} == ticStatute26 1000 200

end MaGlobal.Y2026
