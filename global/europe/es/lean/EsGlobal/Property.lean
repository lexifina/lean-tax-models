import EsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ES 2025: transfer duties on purchases (4400); IBI (4100), Madrid

Source: RDLeg 1/1993 (TRLITPAJD), BOE consolidado (`es/law/itpajd.html`); sha256 in `law/SHA256SUMS`.
* art. 11.1 a): "Si la Comunidad Autónoma no hubiese aprobado el tipo a que se refiere el párrafo anterior, se aplicará el 6 por 100 a la transmisión de inmuebles"


## Impuesto sobre Bienes Inmuebles, Madrid 2025 (pass 3)
Sources (sha256 in `law/SHA256SUMS`):
* **TRLRHL** (RDLeg 2/2004, BOE consolidated text, `es/law/trlrhl.html`): art. 65 "La base imponible de este impuesto
  estará constituida por el valor catastral de los bienes inmuebles"; art. 71.1 "La cuota íntegra de este impuesto
  será el resultado de aplicar a la base liquidable el tipo de gravamen".
* **Ordenanza Fiscal reguladora del Impuesto sobre Bienes Inmuebles (Madrid), de 15 de diciembre de 1989**, as
  amended by the Pleno del Ayuntamiento de Madrid (BOCM núm. 308, 27 de diciembre de 2024, BOCM-20241227-61;
  `es/law/madrid_ibi_bocm20241227_61.pdf`): art. 8.2 "El tipo de gravamen aplicable a los bienes inmuebles de
  naturaleza urbana queda fijado en el 0,428 %, el de los bienes de naturaleza rústica en el 0,567 % y el de los
  bienes inmuebles de características especiales en el 1,141 %"; art. 3.2 "Estarán asimismo exentos, los inmuebles
  de naturaleza rústica o urbana cuya cuota líquida por este impuesto no supere los seis euros"; "La ordenanza
  entrará en vigor el 1 de enero de 2025" (the preamble: "de un tipo de gravamen del 0,442 % al 0,428 %").
Base: the asset's `assessed` value is the valor catastral; without it the market value stands in. All real estate
is urban (0,428 %). Not read: the differentiated rates for non-residential uses above a value threshold (art. 8.3,
which the preamble says exist), the base-liquidable reduction (TRLRHL arts. 66-70) and the bonificaciones: grade B.
-/

namespace EsGlobal.Property
open TaxKernel TaxKernel.Global

def d0 : TransferDuty :=
  { name := "Impuesto sobre Transmisiones Patrimoniales Onerosas (inmuebles)",   sched := Schedule.flat 600,   kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem d0_valid : TaxKernel.Global.TransferDuty.wf d0 = true := by decide
/-- Ordenanza IBI Madrid art. 8.2 (BOCM 27.12.2024): tipo urbano 0,428 % (thousandths of a percent). -/
def tipoUrbanoMadrid2025 : Int := 428
/-- TRLRHL arts. 65, 71.1: cuota = valor catastral x tipo (euros, rounded down); art. 3.2: exempt if not above 6 euros. -/
def ibiMadrid (vc : Int) : Int :=
  let c := divR .down (pos vc * tipoUrbanoMadrid2025) 100000
  if c ≤ 6 then 0 else c
def municipalHomeIbi? (year : Nat) (asset : Asset) (index : Nat) : Option Charge := do
  guard (asset.kind == .home && asset.assessed ≥ 0 && (year == 2025 || year == 2026))
  let rule : Option (String × String × Int × Bool) := match asset.region with
    | "03065" => if year == 2025 then some ("Elx", "Ordenanza IBI Elx art. 2.1 (BOP 248, 27.12.2024)", 8469, false) else none -- «en el 0,8469%» desde 1.1.2025
    | "03133" => some ("Torrevieja", "Ordenanza IBI Torrevieja arts. 2–3 (BOP 247, 29.12.2020)", 4000, true) -- «bienes urbanos ... 0,40 %»; «cuota líquida ... inferior a 5 euros»
    | _ => none
  let (municipality, ordinance, ratePerMillion, hasUrbanMinimum) ← rule
  let dueCents := fun base =>
    let quota := divR .halfUp (pos base * ratePerMillion) 10000
    if hasUrbanMinimum && quota < 500 then 0 else quota
  return charge .propertyRecurrent s!"Impuesto sobre Bienes Inmuebles ({municipality})" asset.assessed id
    (fun base => divR .halfUp (dueCents base) 100) (event := s!"asset {index + 1}") (level := .local)
    (statute := s!"TRLRHL arts. 65, 71; {ordinance}; cuota líquida (céntimos): {dueCents asset.assessed}")

def ibiCharges (as : List Asset) (year : Nat := 2025) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind.isRealEstate).map fun (a, i) =>
    (municipalHomeIbi? year a i).getD <|
      charge .propertyRecurrent "Impuesto sobre Bienes Inmuebles (Madrid)" a.statutoryValue (fun v => v) (fun v => ibiMadrid v)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := "TRLRHL arts. 65, 71; Ordenanza Fiscal IBI Madrid arts. 3.2, 8.2 (BOCM 27.12.2024: 0,428 %)")

/-- 2 Dec 2026: Ley 22/2009 art. 49.1 a): the region where the property lies sets the rate of the transfer tax on
real property (`purchases[].region`). General rates only, each read in the consolidated text on boe.es on 2 Dec 2026;
reduced rates (main home, young buyers, large families, protected housing) need facts the line does not give.
A scale is the tariff by brackets of the value (the «tipo medio» of the tariff applied to the whole base). -/
def itpRegional (p : Purchase) : Option (Schedule × String) :=
  let r := p.region
  if ["Andalucía", "Andalucia", "AN"].contains r then
    some (Schedule.flat 700, "Ley 5/2021 de Tributos Cedidos de Andalucía art. 41 (tipo general 7 %)")
  else if ["Aragón", "Aragon", "AR"].contains r then
    some (Schedule.ofList [(0, 800), (400000, 850), (450000, 900), (500000, 950), (750000, 1000)],
      "Aragón DLeg 1/2005 art. 121-1 (escala 8 % a 10 % según el valor del bien)")
  else if ["Asturias", "Principado de Asturias", "AS"].contains r then
    some (Schedule.ofList [(0, 800), (300000, 900), (500000, 1000)],
      "Asturias DLeg 2/2014 art. 26 (tarifa 8 % hasta 300.000, 9 % hasta 500.000, 10 % más)")
  else if ["Illes Balears", "Islas Baleares", "Baleares", "Balears", "IB"].contains r then
    some (Schedule.ofList [(0, 800), (400000, 900), (600000, 1000), (1000000, 1200), (2000000, 1300)],
      "Illes Balears DLeg 1/2014 art. 10 a) (tarifa 8 % a 13 %)")
  else if ["Canarias", "Islas Canarias", "CN"].contains r then
    some (Schedule.flat 650, "Canarias DLeg 1/2009, tipo de gravamen general TPO a) (6,5 %)")
  else if ["Cantabria", "CB"].contains r then
    some (Schedule.flat 900, "Cantabria DLeg 62/2008 art. 9 A) (tipo general 9 %)")
  else if ["Castilla-La Mancha", "Castilla La Mancha", "CM"].contains r then
    some (Schedule.flat 900, "Castilla-La Mancha Ley 8/2013 art. 19.1 (tipo general 9 %)")
  else if ["Castilla y León", "Castilla y Leon", "CL"].contains r then
    some (Schedule.ofList [(0, 800), (250000, 1000)],
      "Castilla y León DLeg 1/2013 arts. 24.1 a) y 25.1 (8 %; 10 % sobre el exceso de 250.000)")
  else if ["Cataluña", "Cataluna", "Catalunya", "Catalonia", "CT"].contains r then
    some (Schedule.ofList [(0, 1000), (600000, 1100), (900000, 1200), (1500000, 1300)],
      "Cataluña DLeg 1/2024 art. 641-1.1 (tarifa 10 % a 13 %)")
  else if ["Extremadura", "EX"].contains r then
    some (Schedule.ofList [(0, 800), (360000, 1000), (600000, 1100)],
      "Extremadura DLeg 1/2018 art. 36 (tarifa 8 %, 10 %, 11 %)")
  else if ["Galicia", "GA"].contains r then
    some (Schedule.flat 800, "Galicia DLeg 1/2011 art. 14 Uno 1 (tipo general 8 %)")
  else if ["Murcia", "Región de Murcia", "Region de Murcia", "MC"].contains r then
    some (Schedule.flat 775, "Región de Murcia DLeg 1/2010, TPO apartado 1 (7,75 %, redacción en vigor desde 25.7.2025)")
  else if ["La Rioja", "Rioja", "RI"].contains r then
    some (Schedule.flat 700, "La Rioja Ley 10/2017 art. 44.1 (tipo general 7 %)")
  else if ["Comunitat Valenciana", "Comunidad Valenciana", "Valencia", "València", "VC"].contains r then
    -- art. 13 Uno as worded with effect from 1 June 2026 (Ley 5/2025 art. 26); the line carries no purchase date.
    some (Schedule.flat (if p.price > 1000000 then 1100 else 900),
      "Comunitat Valenciana Ley 13/1997 art. 13 Uno (9 %; 11 % si el valor supera 1.000.000; hechos imponibles desde 1.6.2026)")
  else none

def itpCharges (ps : List Purchase) : List Charge :=
  ps.zipIdx.flatMap fun (p, i) =>
    let (sched, st) := (itpRegional p).getD
      (Schedule.flat 600, "TRLITPAJD art. 11.1 a) (6 %, tipo supletorio); Comunidad de Madrid: DLeg 1/2010 (6 %)")
    let duty : TransferDuty := { d0 with sched := sched }
    (duty.charges [p] st).map fun c => { c with event := s!"purchase {i + 1}" }

/-- Andalucía, Ley 5/2021 art. 43.1: «a) Se aplicará el tipo del 6% siempre que el inmueble se destine a vivienda
habitual del adquirente y que el valor de la misma no sea superior a 150.000 euros. b) Se aplicará el tipo del 3,5%
siempre que el adquirente sea menor de 35 años, que el inmueble se destine a su vivienda habitual y que el valor de
la misma no sea superior a 150.000 euros». The key purchases[].habitualHome states the use; the buyer is the first
adult. The 3,5 % cases of letters c) to g) (disability, large family, victims, depopulated areas) need other facts. -/
def itpChargesAt (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«purchases».arr g.raw).toList
  let age : Int := match g.household.adults.head? with
    | some a => (a.age : Int)
    | none => 99
  g.purchases.zipIdx.flatMap fun (p, i) =>
    let habitual := TaxKernel.K.«habitualHome».bool (js.getD i Lean.Json.null)
    if ["Andalucía", "Andalucia", "AN"].contains p.region && p.kind == .home && habitual && p.price ≤ 150000 then
      let duty : TransferDuty := { d0 with sched := Schedule.flat (if age < 35 then 350 else 600) }
      (duty.charges [p] "Ley 5/2021 de Tributos Cedidos de Andalucía art. 43.1 a) (6 %: vivienda habitual de valor no superior a 150.000 euros), b) (3,5 %: adquirente menor de 35 años)").map
        fun c => { c with event := s!"purchase {i + 1}" }
    else (itpCharges [p]).map fun c => { c with event := s!"purchase {i + 1}" }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 transfer duties", covers := [.transactions],
     run := fun args g prev =>
       -- 2 Dec 2026: Ley 22/2009 art. 49: the region of the property sets the rate. `purchases[].region`:
       -- Andalucía: Ley 5/2021 (BOE-A-2021-17915, consolidated) art. 41: general rate 7 % (the reduced rates of
       -- art. 43, 6 % / 3,5 % for a main home up to 150.000 euros, need facts the line does not give);
       -- Comunidad de Madrid: DLeg 1/2010, modalidad TPO: «se aplicará el tipo del 6 por 100»;
       -- any other or no region: the state default of art. 11.1 a) (the other regions' rates are not coded).
       -- the other regions: `itpRegional` above; no or unknown region: the state default.
       itpChargesAt g },
   { name := "4100 IBI (Madrid)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       ibiCharges g.assets g.year }]

def absent : List Absent :=
  []

def notes : List String := ["ES 4400: BOE consolidado (current text with amendment notes)", "ES 4100: IBI Madrid 2025 tipo urbano 0,428 % (BOCM 27.12.2024, BOCM-20241227-61)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty then ["the Comunidad de Madrid's own rate (DLeg 1/2010, not reached) replaces the 6 % default; new dwellings sold by developers bear IVA + AJD instead (not separated)"] else [])
  ++ (if g.assets.any (fun a => a.kind.isRealEstate && a.assessed < 0) then ["4100 IBI: no valor catastral given: the market value stands in"] else [])
  ++ (if (g.year == 2025 || g.year == 2026) && g.assets.any (fun a => a.kind == .home && (a.region == "03065" || a.region == "03133")) then ["4100 IBI Elx / Torrevieja: ordinary urban home; assessed value used as base liquidable. Base reductions, bonuses, surcharges and rural assessments are not calculated."] else [])
  ++ (if g.assets.any (fun a => a.kind == .realEstate || a.kind == .land) then ["4100 IBI: differentiated rates for non-residential uses (ordenanza art. 8.3, not read), recargo on empty dwellings (TRLRHL art. 72.4), bonificaciones and the base-liquidable reduction (arts. 66-70) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d0.amount { kind := .home, price := 200000 } == 12000
#guard d0.amount { kind := .home, price := 2000000 } == 120000
-- valor catastral 200 000 x 0,428 % = 856
#guard ibiMadrid 200000 == 856
-- art. 3.2: a cuota of 6 euros or less is exempt (1 400 x 0,428 % = 5,99)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibiMadrid 1400 == 0
#guard ibiMadrid 1700 == 7

end EsGlobal.Property
