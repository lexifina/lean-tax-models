import CuGlobal.Pit
import CuGlobal.HomeGifts
import CuGlobal.VehicleGifts
import CuGlobal.IdleLand
import CuGlobal.Motorcycles
import CuGlobal.SpecialVehicles
import CuGlobal.AnimalVehicles
import CuGlobal.LargePassengers
import CuGlobal.MotorCargo
import CuGlobal.InlandVessels
import CuGlobal.MaritimeVessels
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Cuba 2025: Impuesto sobre Transmisión de Bienes y Herencias (4400, 4300)

Source: Ley 113 as modified (Gaceta Oficial 4 de febrero de 2021; `world/B13-caribbean/cu/law/l113.txt`), applied in
2025 by Ley 174 art. 90 ("de conformidad con lo establecido en la Ley 113").
* **art. 205 a)**: transfers of real estate and registered movables "con el cuatro por ciento (4 %) sobre el valor
  del bien o derecho que se adquiera" (base: art. 201, the declared value or the official reference value).
* **art. 205 d)** and **Anexo No. 3**: inheritances and legacies, on each heir's share: spouses, ascendants and
  descendants exempt to $1.000, then 2 % … 25 % above $1.000.000; siblings 4 % … 35 %; uncles, aunts, nephews, nieces
  8 % … 50 %; others 14 % … 65 %. The Anexo lists brackets without saying whether the rate is marginal or applies to
  the whole share: marginal taken (flagged).
-/

namespace CuGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

def transmision : TransferDuty :=
  { name := "Impuesto sobre Transmisión de Bienes (4 %)", sched := Schedule.flat 400,
    kinds := [.home, .realEstate, .land, .vehicle] }

-- provenance: property (well-formedness of the parameter record)
theorem transmision_valid : TaxKernel.Global.TransferDuty.wf transmision = true := by decide
/-- Ley 113 arts. 203-204: private home/vehicle sale base is the price if it is
"igual o superior al valor referencial mínimo ...; en caso contrario ... este último".
Art. 206: the ordinary 4% rate (art.205(a), "cuatro por ciento (4 %)")
"se incrementa en un ciento por ciento (100 %) por cada vehículo que posea".
2025: Ley174 art.90.1-2; 2026: Ley181 art.74.1-2. National Cuba.
Household home/vehicle purchases default to an ordinary sale between individuals.
cuSellerClass identifies another seller class; such classes are not computed here.
The existing assessed field supplies the official minimum, never a generated price.
Absent cuVehiclesAlreadyOwned means the ordinary first-vehicle case; positive counts
state the exception under art.206. Sources and all conditions: owners/CU/FIXES.md CU-02. -/
def privateKind (p : Purchase) : Bool := p.kind == .home || p.kind == .vehicle

def purchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  ((TaxKernel.K.«purchases».arr g.raw)[i]?).getD Lean.Json.null

def ordinaryPrivate (g : CanonGlobal) (j : Lean.Json) : Bool :=
  g.entity == .household && TaxKernel.K.«cuSellerClass».str j "individual" == "individual"

/-- Ley113art198: ordinary acquisitions require domestic situs; the foreign extension names inheritance/gifts. -/
def foreignPurchase (j : Lean.Json) : Bool :=
  TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU")

/-- model review, 2 Dec 2026 (key request CU purchases[].byNotarialDeed; X-71c9f2fe). Ley 113 art. 196: the tax falls on
«las transmisiones de bienes muebles e inmuebles, sujetos a registro público, escritura notarial o que se dispongan
mediante resolución administrativa o judicial»; art. 205 a): 4 % «sobre el valor del bien o derecho que se adquiera».
A purchase of movables outside the listed kinds (company participations, shares, a business) is charged only when the
line states `byNotarialDeed` or `registered` true. -/
def deedPurchase (p : Purchase) (j : Lean.Json) : Bool :=
  !transmision.kinds.contains p.kind && (TaxKernel.K.«byNotarialDeed».bool j || TaxKernel.K.«registered».bool j)

def purchaseDuty (g : CanonGlobal) (p : Purchase) (j : Lean.Json) : Option TransferDuty :=
  if deedPurchase p j && !foreignPurchase j then some { transmision with kinds := [p.kind] }
  else if !transmision.kinds.contains p.kind then none
  else if foreignPurchase j then none
  else if privateKind p then
    if !ordinaryPrivate g j || p.assessed < 0 || (p.kind == .vehicle && TaxKernel.K.«cuVehiclesAlreadyOwned».int j < 0) then none
    else
      let owned := if p.kind == .vehicle then pos (TaxKernel.K.«cuVehiclesAlreadyOwned».int j) else 0
      some { transmision with
        higherOfAssessed := true
        name := (if owned > 0 then "Impuesto sobre Transmisión de Bienes (vehículos)" else transmision.name)
        sched := Schedule.flat (400 * (1 + owned)) }
  else some transmision

def purchaseStatute (g : CanonGlobal) (p : Purchase) : String :=
  if privateKind p then
    "Ley 113 arts. 203-206; " ++ (if g.year == 2026 then "Ley 181 (2026) art. 74.1-2" else "Ley 174 (2025) art. 90.1-2")
  else "Ley 113 art. 205 a) (4 %); Ley 174 art. 90"

def purchaseCharges (g : CanonGlobal) : List Charge :=
  g.purchases.zipIdx.flatMap fun (p, i) =>
    match purchaseDuty g p (purchaseJson g i) with
    | none => []
    | some d => (d.charges [p] (purchaseStatute g p)).map fun c => { c with event := s!"purchase {i + 1}" }

def purchaseUnsupported (g : CanonGlobal) : List String :=
  g.purchases.zipIdx.flatMap fun (p, i) =>
    if transmision.kinds.contains p.kind && foreignPurchase (purchaseJson g i) then
      [s!"4400 purchase {i + 1}: foreign property situs outside the ordinary purchase scope; not computed (Ley113 art198)"]
    else if !privateKind p then []
    else if !ordinaryPrivate g (purchaseJson g i) then
      [s!"4400 purchase {i + 1}: purchaser/seller class outside ordinary transfers between individuals; not modelled (Ley 113 arts. 203-204)"]
    else if p.assessed < 0 then
      [s!"4400 purchase {i + 1}: statutory reference minimum (assessed) not supplied; not computed (Ley 113 arts. 203-204)"]
    else if p.kind == .vehicle && TaxKernel.K.«cuVehiclesAlreadyOwned».int (purchaseJson g i) < 0 then
      [s!"4400 purchase {i + 1}: negative previously owned vehicle count; not computed (Ley 113 art. 206)"]
    else []

def transF : Family :=
  { name := "4400 transmisión de bienes", covers := [.transactions], run := fun _ g _ => purchaseCharges g }

def esc (rows : List (Int × Int)) : Schedule := Schedule.ofList rows
def classes : List TaxClass :=
  [{ allowance := 0, sched := esc [(0, 0), (1000, 200), (5000, 300), (15000, 500), (30000, 700), (50000, 1000), (100000, 1300), (250000, 1600), (500000, 1900), (750000, 2200), (1000000, 2500)] },
   { allowance := 0, sched := esc [(0, 400), (5000, 600), (15000, 800), (30000, 1000), (50000, 1400), (100000, 1800), (250000, 2200), (500000, 2600), (750000, 3000), (1000000, 3500)] },
   { allowance := 0, sched := esc [(0, 800), (5000, 1200), (15000, 1600), (30000, 2000), (50000, 2500), (100000, 3000), (250000, 3500), (500000, 4000), (750000, 4500), (1000000, 5000)] },
   { allowance := 0, sched := esc [(0, 1400), (5000, 1900), (15000, 2400), (30000, 2900), (50000, 3500), (100000, 4100), (250000, 4700), (500000, 5300), (750000, 6000), (1000000, 6500)] }]
def classOf (r : Relation) : Nat :=
  match r with
  | .spouse | .child | .grandchild | .parent => 0
  | .sibling => 1
  | .nieceNephew => 2
  | _ => 3
def herencias : InheritanceTax :=
  { name := "Impuesto sobre Herencias (Anexo 3)", classOf := classOf, classes := classes }

-- provenance: property (well-formedness of the parameter record)
theorem herencias_valid : TaxKernel.Global.InheritanceTax.wf herencias = true := by decide
/-- Match canonical transfers with their original factual records before selecting inheritances. -/
def inheritanceLines (g : CanonGlobal) : List (Transfer × Lean.Json) :=
  (g.transfers.zip (TaxKernel.K.«transfers».arr g.raw).toList).filter fun (t,_) => t.kind == .inheritance

/-- Ley113art198 extends foreign situs only to "personas naturales cubanas con
residencia permanente"; art207 credits similar foreign tax "solo hasta su límite".
These foreign eligibility/credit facts are not supplied by the generic Transfer.
Art200(d) remains donation-specific; charity is not proof of art200(a) status.
Annual continuation:2025Ley174art90.1;2026Ley181art74.1. -/
def inheritanceIssue (t : Transfer) (j : Lean.Json) : Option String :=
  if t.relation == .charity then
    some "generic charity does not establish the recipient legal class for inheritance exemption (Ley113 art200(a)/(d))"
  else if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") || TaxKernel.K.«foreignTaxPaid».int j != 0 then
    some "foreign property eligibility or foreign-tax-credit conditions not modelled (Ley113 arts198,207)"
  else none

def inheritanceCharges (g : CanonGlobal) : List Charge :=
  (inheritanceLines g).zipIdx.flatMap fun ((t,j),i) =>
    if (inheritanceIssue t j).isSome then []
    else (herencias.charges [t] "Ley 113 art. 205 d), Anexo No. 3 (marginal reading)").map fun c =>
      { c with event := s!"inheritance {i + 1}" }

def inheritanceUnsupported (g : CanonGlobal) : List String :=
  (inheritanceLines g).zipIdx.flatMap fun ((t,j),i) =>
    if t.value == 0 && t.assessed <= 0 && TaxKernel.K.«foreignTaxPaid».int j == 0 then []
    else match inheritanceIssue t j with
      | none => []
      | some why => [s!"4300 inheritance {i + 1}: {why}; not computed"]

def herF : Family :=
  { name := "4300 herencias", covers := [.estate],
    run := fun _ g _ => inheritanceCharges g ++ CuGlobal.HomeGifts.charges g ++ CuGlobal.VehicleGifts.charges g }

def families : List Family := [transF, herF, CuGlobal.IdleLand.family, CuGlobal.Motorcycles.family, CuGlobal.SpecialVehicles.family, CuGlobal.AnimalVehicles.family, CuGlobal.LargePassengers.family, CuGlobal.MotorCargo.family, CuGlobal.InlandVessels.family, CuGlobal.MaritimeVessels.family]

def absent : List Absent :=
  [{ oecd := .wealth, why := "Not levied (convention R5-3k-G, pass 12): Constitución (2019) art. 108 m): \"establecer, modificar o extinguir los tributos\" (`cu/law/const_art-108.md`). no law read in this build levies a recurrent tax on net wealth (laws read include: Ley 113 arts. 132-150; Ley 174 (2025) art. 69; Ley 113/2012 arts. 73 párr. 2, 98, 99: personas jurídicas extranjeras sin establecimiento permanente 4 % of gross income, retenido por el pagador; 1.x model (see its summary.json); Ley 174 art. 19; Ley 174 art. 91)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  CuGlobal.HomeGifts.unsupported g
  ++ inheritanceUnsupported g
  ++ when ((inheritanceLines g).any fun (t,j) => (inheritanceIssue t j).isNone) "Anexo No. 3 read as marginal brackets (the Anexo does not say); art. 208 20 % relief for dependent heirs not modelled"
  ++ purchaseUnsupported g
  ++ CuGlobal.IdleLand.unsupported g
  ++ CuGlobal.Motorcycles.unsupported g
  ++ CuGlobal.VehicleGifts.unsupported g
  ++ CuGlobal.SpecialVehicles.unsupported g
  ++ CuGlobal.AnimalVehicles.unsupported g
  ++ CuGlobal.LargePassengers.unsupported g
  ++ CuGlobal.MotorCargo.unsupported g
  ++ CuGlobal.InlandVessels.unsupported g
  ++ CuGlobal.MaritimeVessels.unsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard transmision.amount { kind := .home, price := 1000000 } == 40000
#guard herencias.tax { kind := .inheritance, value := 1000, relation := .child } == 0
#guard herencias.tax { kind := .inheritance, value := 5000, relation := .child } == 80
#guard herencias.tax { kind := .inheritance, value := 5000, relation := .unrelated } == 700

end CuGlobal.Transfers
