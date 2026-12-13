import EsGlobal.Place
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
  let rule : Option (String × String × Int × Bool) := match EsGlobal.EsMunicipality.ofText asset.region with
    | .elx => if year == 2025 then some ("Elx", "Ordenanza IBI Elx art. 2.1 (BOP 248, 27.12.2024)", 8469, false) else none -- «en el 0,8469%» desde 1.1.2025
    | .torrevieja => some ("Torrevieja", "Ordenanza IBI Torrevieja arts. 2–3 (BOP 247, 29.12.2020)", 4000, true) -- «bienes urbanos ... 0,40 %»; «cuota líquida ... inferior a 5 euros»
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
  if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.andalucia) then
    some (Schedule.flat 700, "Ley 5/2021 de Tributos Cedidos de Andalucía art. 41 (tipo general 7 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.aragon) then
    some (Schedule.ofList [(0, 800), (400000, 850), (450000, 900), (500000, 950), (750000, 1000)],
      "Aragón DLeg 1/2005 art. 121-1 (escala 8 % a 10 % según el valor del bien)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.asturias) then
    -- art. 26: «el tipo de gravamen que resulte de la siguiente tarifa atendiendo al valor íntegro del bien»: one rate
    -- on the whole base, chosen by the value (not brackets). The line gives the value as the price.
    some (Schedule.flat (if p.price ≤ 300000 then 800 else if p.price ≤ 500000 then 900 else 1000),
      "Asturias DLeg 2/2014 art. 26 (tipo único según el valor íntegro: 8 % hasta 300.000, 9 % hasta 500.000, 10 % más)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.illesBalears) then
    some (Schedule.ofList [(0, 800), (400000, 900), (600000, 1000), (1000000, 1200), (2000000, 1300)],
      "Illes Balears DLeg 1/2014 art. 10 a) (tarifa 8 % a 13 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.canarias) then
    some (Schedule.flat 650, "Canarias DLeg 1/2009, tipo de gravamen general TPO a) (6,5 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.cantabria) then
    some (Schedule.flat 900, "Cantabria DLeg 62/2008 art. 9 A) (tipo general 9 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.castillaLaMancha) then
    some (Schedule.flat 900, "Castilla-La Mancha Ley 8/2013 art. 19.1 (tipo general 9 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.castillaYLeon) then
    some (Schedule.ofList [(0, 800), (250000, 1000)],
      "Castilla y León DLeg 1/2013 arts. 24.1 a) y 25.1 (8 %; 10 % sobre el exceso de 250.000)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.cataluna) then
    some (Schedule.ofList [(0, 1000), (600000, 1100), (900000, 1200), (1500000, 1300)],
      "Cataluña DLeg 1/2024 art. 641-1.1 (tarifa 10 % a 13 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.extremadura) then
    some (Schedule.ofList [(0, 800), (360000, 1000), (600000, 1100)],
      "Extremadura DLeg 1/2018 art. 36 (tarifa 8 %, 10 %, 11 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.galicia) then
    some (Schedule.flat 800, "Galicia DLeg 1/2011 art. 14 Uno 1 (tipo general 8 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.murcia) then
    some (Schedule.flat 775, "Región de Murcia DLeg 1/2010, TPO apartado 1 (7,75 %, redacción en vigor desde 25.7.2025)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.laRioja) then
    some (Schedule.flat 700, "La Rioja Ley 10/2017 art. 44.1 (tipo general 7 %)")
  else if (EsGlobal.EsCommunity.ofText r == EsGlobal.EsCommunity.comunitatValenciana) then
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
    if (EsGlobal.EsCommunity.ofText p.region == EsGlobal.EsCommunity.andalucia) && p.kind == .home && habitual && p.price ≤ 150000 then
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
  ++ (if (g.year == 2025 || g.year == 2026) && g.assets.any (fun a => a.kind == .home && [EsGlobal.EsMunicipality.elx, EsGlobal.EsMunicipality.torrevieja].contains (EsGlobal.EsMunicipality.ofText a.region)) then ["4100 IBI Elx / Torrevieja: ordinary urban home; assessed value used as base liquidable. Base reductions, bonuses, surcharges and rural assessments are not calculated."] else [])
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

/-! O2C 13 Dec 2026: exact values from the regional texts (mirror copies in law/, ARCHIVE_INDEX lines es_itp_*).
`itp` = the duty on one home purchase in the region, whole euros (TransferDuty rounds down). -/
def itpO2c (region : String) (price : Int) : List Int :=
  (itpCharges [{ kind := .home, price := price, region := region }]).map (·.due)

-- provenance: statute (Asturias DLeg 2/2014 art. 26: «el tipo de gravamen que resulte de la siguiente tarifa atendiendo
-- al valor íntegro del bien»: «Entre 0 y 300.000 euros | 8», «Entre 300.000,01 y 500.000 euros | 9», «Más de 500.000 euros | 10»;
-- one rate on the whole value: 300000 x 8 % = 24000; 300001 x 9 % = 27000,09 -> 27000; 500000 x 9 % = 45000;
-- 500001 x 10 % = 50000,1 -> 50000; 623457 x 10 % = 62345,7 -> 62345)
#guard [300000, 300001, 500000, 500001, 623457].map (itpO2c "Asturias") == [[24000], [27000], [45000], [50000], [62345]]
-- provenance: statute (Aragón DLeg 1/2005 art. 121-1 escala: «0 | 0 | 400.000,00 | 8,00%», «400.000,00 | 32.000,00 | 50.000,00 | 8,50%»,
-- «450.000,00 | 36.250,00 | 50.000,00 | 9,00%», «500.000,00 | 40.750,00 | 250.000,00 | 9,50%», «750.000,00 | 64.500,00 | en adelante | 10,00%»;
-- 400000 -> 32000; 450000 -> 36250; 500000 -> 40750; 750100 -> 64500 + 100 x 10 % = 64510; 762345 -> 64500 + 12345 x 10 % = 65734,5 -> 65734;
-- 456789 -> 36250 + 6789 x 9 % = 36861,01 -> 36861)
#guard [400000, 450000, 456789, 500000, 750100, 762345].map (itpO2c "Aragón") == [[32000], [36250], [36861], [40750], [64510], [65734]]
-- provenance: statute (Illes Balears DLeg 1/2014 art. 10 a) tarifa: «0 | 0 | 400.000 | 8», «400.000,01 | 32.000 | 200.000 | 9»,
-- «600.000,01 | 50.000 | 400.000 | 10», «1.000.000,01 | 90.000 | 2.000.000 | 12», «2.000.000,01 | 210.000 | En adelante | 13»;
-- 600000 -> 50000; 1000000 -> 90000; 2000000 -> 210000; 2000100 -> 210000 + 100 x 13 % = 210013;
-- 2012345 -> 210000 + 12345 x 13 % = 211604,85 -> 211604)
#guard [600000, 1000000, 2000000, 2000100, 2012345].map (itpO2c "Illes Balears") == [[50000], [90000], [210000], [210013], [211604]]
-- provenance: statute (Cataluña DLeg 1/2024 art. 641-1.1: «0,00 | 0,00 | 600.000,00 | 10», «600.000,00 | 60.000,00 | 300.000,00 | 11»,
-- «900.000,00 | 93.000,00 | 600.000,00 | 12», «1.500.000,00 | 165.000,00 | En adelante | 13»;
-- 600000 -> 60000; 900000 -> 93000; 1500100 -> 165000 + 13 = 165013; 1512345 -> 165000 + 1604,85 -> 166604)
#guard [600000, 900000, 1500000, 1500100, 1512345].map (itpO2c "Cataluña") == [[60000], [93000], [165000], [165013], [166604]]
-- provenance: statute (Extremadura DLeg 1/2018 art. 36.1: «Entre 0 y 360.000 euros | 8%», «Entre 360.000,01 y 600.000 euros | 10%»,
-- «Más de 600.000 euros | 11%»; 36.2 «la suma de las cuotas correspondientes a las cantidades situadas dentro de cada escalón»;
-- 360000 -> 28800; 600000 -> 28800 + 24000 = 52800; 600100 -> 52811; 612345 -> 52800 + 1357,95 -> 54157)
#guard [360000, 600000, 600100, 612345].map (itpO2c "Extremadura") == [[28800], [52800], [52811], [54157]]
-- provenance: statute (Castilla y León DLeg 1/2013 art. 24.1 a) «el 8 por 100»; art. 25.1 «cuya base imponible supere los 250.000 euros,
-- se aplicará el tipo general a esta cantidad y un tipo incrementado del 10 por 100 a la parte de la base que exceda»;
-- 250000 -> 20000; 250100 -> 20010; 262345 -> 20000 + 1234,5 -> 21234)
#guard [250000, 250100, 262345].map (itpO2c "Castilla y León") == [[20000], [20010], [21234]]
-- provenance: statute (one general rate: Canarias DLeg 1/2009 «con carácter general el tipo del 6,5%»: 123600 x 6,5 % = 8034;
-- Cantabria DLeg 62/2008 art. 9 A) «el tipo del 9 por ciento» and Castilla-La Mancha Ley 8/2013 art. 19.1 «el tipo de gravamen del 9 por ciento»:
-- 123500 x 9 % = 11115; Galicia DLeg 1/2011 art. 14 Uno 1 «será del 8 %»: 123475 x 8 % = 9878; Murcia DLeg 1/2010 art. 6.1 «será del 7,75 %»:
-- 123600 x 7,75 % = 9579; La Rioja Ley 10/2017 art. 44.1 7 % and Andalucía Ley 5/2021 art. 41 «el tipo de gravamen del 7%»: 123500 x 7 % = 8645;
-- no regional rule (Madrid line): TRLITPAJD art. 11.1 a) «se aplicará el 6 por 100»: 123500 x 6 % = 7410)
#guard [itpO2c "Canarias" 123600, itpO2c "Cantabria" 123500, itpO2c "Castilla-La Mancha" 123500, itpO2c "Galicia" 123475,
    itpO2c "Murcia" 123600, itpO2c "La Rioja" 123500, itpO2c "Andalucía" 123500, itpO2c "Madrid" 123500]
  == [[8034], [11115], [11115], [9878], [9579], [8645], [8645], [7410]]
-- provenance: statute (Comunitat Valenciana Ley 13/1997 art. 13 Uno: «El 9 %»; «cuando el valor ... sea superior a un millón de euros,
-- el tipo aplicable será el 11 %»: 123500 -> 11115; 1000000 x 9 % = 90000; 1000001 x 11 % = 110000,11 -> 110000)
#guard [123500, 1000000, 1000001].map (itpO2c "Comunitat Valenciana") == [[11115], [90000], [110000]]

def itpAndO2c (age : Nat) (price : Int) : List Int :=
  (itpChargesAt { (default : CanonGlobal) with
      household := { id := "t", adults := [{ age := age }] },
      purchases := [{ kind := .home, price := price, region := "Andalucía" }],
      raw := Lean.Json.mkObj [("purchases", Lean.Json.arr #[Lean.Json.mkObj [("habitualHome", true)]])] }).map (·.due)
-- provenance: statute (Andalucía Ley 5/2021 art. 43.1 a) «el tipo del 6% siempre que el inmueble se destine a vivienda habitual
-- ... valor ... no sea superior a 150.000 euros», b) «el tipo del 3,5% siempre que el adquirente sea menor de 35 años»;
-- age 34, 150000 x 3,5 % = 5250; age 35, 150000 x 6 % = 9000; 150001 above the cap: art. 41 7 % = 10500,07 -> 10500)
#guard [itpAndO2c 34 150000, itpAndO2c 35 150000, itpAndO2c 30 150001] == [[5250], [9000], [10500]]

-- provenance: statute (Ordenanza IBI Torrevieja, BOP Alicante 247, 29.12.2020: «los bienes urbanos, queda fijado en el 0,40 %»;
-- «cuota líquida sea inferior a 5 euros» exempt; valor catastral 1248 x 0,40 % = 4,992 -> 4,99 < 5 -> 0; 1249 -> 4,996 -> 5,00 -> 5;
-- 123457 -> 493,828 -> 494; 234567 -> 938,268 -> 938; 987654 -> 3950,616 -> 3951)
#guard [1248, 1249, 123457, 234567, 987654].map (fun v => (ibiCharges [{ kind := .home, value := 2 * v, assessed := v, region := "03133" }] 2026).map (·.due))
  == [[0], [5], [494], [938], [3951]]

end EsGlobal.Property
