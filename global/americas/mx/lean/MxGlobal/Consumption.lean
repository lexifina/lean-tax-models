import MxGlobal.Sub
import MxGlobal.Pit
import MxGlobal.ChargeIds
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Mexico 2025: IVA (5111) and IEPS (5121)

Sources: Cámara de Diputados PDFs as archived by the Internet Archive in June 2025 (`mx/law/`, ARCHIVE_INDEX.tsv):
LIVA (capture 2025-06-17, "Última Reforma DOF 12-11-2021") and LIEPS (capture 2025-06-18, quotas "actualizada por
acuerdo DOF … 27-12-2024", i.e. the 2025 amounts). Grade A.
* **LIVA art. 1o**: "la tasa del 16%". **art. 2o-A** 0 %: I a) unprocessed animals and vegetables, b) "Medicinas de
  patente y productos destinados a la alimentación" (not prepared food served: restaurants taxed), i) "Libros,
  periódicos y revistas". **art. 15** exempt services: IV education, V urban passenger transport, IX life and
  agricultural insurance, X interest, XIV medical services; **art. 20** II rent of housing.
* **LIEPS art. 2o I**: A) alcoholic drinks and beer up to 14° G.L. 26.5 %, 14-20° 30 %, above 20° 53 %; C) cigarettes
  160 % "Adicionalmente … una cuota de $0.6445 por cigarro"; other tobacco 160 %; D) fuels: gasoline under 91 octane
  6.4555, diesel 7.0946 pesos per litre; G) flavoured drinks with added sugar $1.6451 per litre; H) fossil fuels
  (carbon): gasolines 17.1107, diesel 20.7623 centavos per litre. The ad valorem rates apply to the value of the
  producer's or importer's sale (before IEPS and IVA): read from the consumer price net of both (includes the retail
  margin: an upper bound, flagged).
-/

namespace MxGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon MxGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1600,
    classOf := fun gd => match gd with
      | .food | .medicines | .books | .newspapers | .water => .zero
      | .education | .transport | .insurance | .financial | .health | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "LIVA art. 1o (16 %), 2o-A I a), b), i) (0 %), 15 IV, V, IX, X, XIV, 20 II (exempt)"

/-- Tab vatclass (1 Dec 2026): LIVA art. 2-A fr. I inc. b) gives 0 % to "productos destinados a la alimentación a excepción
de: ... 3. Caviar, salmón ahumado y angulas", which pay the general 16 % (art. 1). A basket line `food` with sub-category
`"smokedSalmon"`, `"caviar"` or `"elvers"` is taken at 16 %; fresh salmon and other food stay at 0 %. -/
def num3Line (s : Spend) (x : SpendX) : Bool :=
  s.good == .food && (MxGlobal.MxSub.ofText x.sub == MxGlobal.MxSub.«smokedSalmon» || MxGlobal.MxSub.ofText x.sub == MxGlobal.MxSub.«caviar» || MxGlobal.MxSub.ofText x.sub == MxGlobal.MxSub.«elvers»)

/-- The basket with those lines taken as a standard-rated good (only the IVA family sees it). -/
def num3Relabel (g : CanonGlobal) : CanonGlobal :=
  if (consumptionX g).any (fun (s, x) => num3Line s x) then
    { g with consumption := (consumptionX g).map fun (s, x) => if num3Line s x then { s with good := .other } else s }
  else g

def num3Note (g : CanonGlobal) : String :=
  if (consumptionX g).any (fun (s, x) => num3Line s x) then
    "; art. 2-A fr. I inc. b) núm. 3: caviar, smoked salmon and elvers (line sub-category) at 16 %"
  else ""

def vatF0 : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

def vatF : Family :=
  { vatF0 with run := fun a g p => (vatF0.run a (num3Relabel g) p).map fun ch => { ch with statute := ch.statute ++ num3Note g } }

-- tab vatclass: smoked salmon at 16 %, fresh salmon at 0 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard num3Line { good := .food, amount := 100 } { sub := "smokedSalmon" } == true
#guard num3Line { good := .food, amount := 100 } {} == false
#guard num3Line { good := .other, amount := 100 } { sub := "smokedSalmon" } == false

-- L057 (reviewer D17): an excise line with the typed id of the charge it makes (`chargeId`, never printed); only the
-- three alcohol lines carry one, because only they are picked by a later rule (the 2026 carried entries).
structure MxExLine extends ExLine where
  chargeId : Option ChargeId := none

/-- Standard domestic fuel includes LIEPS art. 2o-A I/III in addition to art. 2o I D/H.
Official 2025 quotas: https://www.diputados.gob.mx/LeyesBiblio/pdf/LIEPS.pdf
Article 2o-A amounts are included in retail price and excluded from the IVA base.
The consumption input already supplies the gross retail price; this duty change does not recompute IVA. -/
def linesX : List MxExLine :=
  [{ good := .beer, name := "IEPS (cerveza)", chargeId := some MxGlobal.ChargeIds.IEPSCerveza, advBp := 2650, vatBp := 1600, statute := "LIEPS art. 2o I A) 1 (26.5 %)" },
    { good := .wine, name := "IEPS (vino)", chargeId := some MxGlobal.ChargeIds.IEPSVino, advBp := 2650, vatBp := 1600, statute := "LIEPS art. 2o I A) 1 (26.5 %, up to 14° G.L.)" },
    { good := .spirits, name := "IEPS (bebidas alcohólicas)", chargeId := some MxGlobal.ChargeIds.IEPSBebidasAlcoholicas, advBp := 5300, vatBp := 1600, statute := "LIEPS art. 2o I A) 3 (53 %)" },
    { good := .cigarettes, name := "IEPS (cigarros)", num := 6445, den := 10000, advBp := 16000, vatBp := 1600, statute := "LIEPS art. 2o I C) 1 (160 % + $0.6445 per cigarette, DOF 27-12-2024)" },
    { good := .tobaccoOther, name := "IEPS (puros y otros tabacos)", advBp := 16000, vatBp := 1600, statute := "LIEPS art. 2o I C) 2 (160 %)" },
    { good := .nonAlcoholic, name := "IEPS (bebidas saborizadas)", num := 16451, den := 10000, statute := "LIEPS art. 2o I G) ($1.6451 per litre)" },
    { good := .petrol, name := "IEPS (gasolina + combustibles fósiles)", num := 7196402, den := 1000000, statute := "LIEPS art. 2o I D) 1 a. (6.4555 per litre) + H) 3 (17.1107 centavos per litre) + art. 2o-A I (56.9795 centavos per litre)" },
    { good := .diesel, name := "IEPS (diésel + combustibles fósiles)", num := 7775118, den := 1000000, statute := "LIEPS art. 2o I D) 1 c. (7.0946 per litre) + H) 5 (20.7623 centavos per litre) + art. 2o-A III (47.2895 centavos per litre)" }]

def lines : List ExLine := linesX.map (·.toExLine)

/-- `exciseCharges` with the typed id of each line set on its charge (printed output unchanged: `chargeId` is not printed). -/
def exciseChargesId (xs : List MxExLine) (sp : List Spend) : List Charge :=
  sp.filterMap fun s => (xs.find? (·.good == s.good)).map fun e =>
    charge .excise e.name s.amount id (fun _ => e.duty s) (event := s.good.name) (bearer := .consumer)
      (statute := e.statute) (chargeId := e.chargeId)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The typed version makes the same charges as `AmerCommon.exciseCharges` apart from the unprinted id. -/
theorem exciseChargesId_erase (xs : List MxExLine) (sp : List Spend) :
    (exciseChargesId xs sp).map (fun c => { c with chargeId := none }) = exciseCharges (xs.map (·.toExLine)) sp := by
  unfold exciseChargesId exciseCharges
  rw [List.map_filterMap]
  congr 1; funext s
  simp only [List.find?_map, Function.comp_def]
  cases xs.find? (fun e => e.toExLine.good == s.good) <;> simp [charge]

-- provenance: regression (the typed pick equals the former text pick on one spend of each good)
#guard (let cs := exciseChargesId linesX ([.beer, .wine, .spirits, .cigarettes, .tobaccoOther, .nonAlcoholic, .petrol, .diesel].map fun gd => ({ good := gd, amount := 1000, quantity := 1000 } : Spend)); (cs.filter fun c => c.isId MxGlobal.ChargeIds.IEPSBebidasAlcoholicas || c.isId MxGlobal.ChargeIds.IEPSCerveza || c.isId MxGlobal.ChargeIds.IEPSVino).map (·.tax) == (cs.filter fun c => ["IEPS (bebidas alcohólicas)", "IEPS (cerveza)", "IEPS (vino)"].contains c.tax).map (·.tax))

def exciseF : Family :=
  { name := "5121 excises", covers := [.excise],
    run := fun _ g _ => exciseChargesId linesX g.consumption }

/-- 2025 fix (builder 5, research reviewers I2/I3 c2025/mx.json entry 11): Impuesto sobre Automóviles Nuevos (ISAN), on the
first sale to the public or definitive import of a new car, on its price before IVA (kernel `.listPrice`), booked 5120.
LFISAN art. 3 I with the RMF 2025 Anexo 15 A tariff (DOF 30.12.2024, cuota fija 40 781.53 as corrected DOF 10.1.2025):
up to 370 741.94: 2 %; then 7 414.71 + 5 %, 11 122.30 + 10 % from 444 890.27, 18 537.12 + 15 % from 519 038.87,
40 781.53 + 17 % from 667 335.22, less 7 % of the price above 1 023 744.62 (a marginal 10 % there). Art. 8 II: no ISAN
at a price up to 343 900.23, 50 % exemption from 343 900.24 to 435 606.98 (Anexo 15 B). Limits and cuotas to the whole
peso (differences under 1 peso). Kinds other than cars (camiones, motorcycles) and electric, hybrid and hydrogen cars
(art. 8, other fractions not read) are grade C; the IVA on the ISAN is not added. -/
def isanName : String := "Impuesto sobre Automóviles Nuevos (ISAN)"
def isanVeh25 : List VehicleTax :=
  [{ name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 343900, 370741)], fixed := 0, parts := [(.listPrice, { steps := [(0, 2)], den := 100 })], multiplierBp := 5000,
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23; 50 % exemption, LFISAN art. 8 II second paragraph" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 370741, 435606)], fixed := 7415, parts := [(.listPrice, { steps := [(370741, 5)], den := 100 })], multiplierBp := 5000,
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23; 50 % exemption, LFISAN art. 8 II second paragraph" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 435606, 444890)], fixed := 7415, parts := [(.listPrice, { steps := [(370741, 5)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 444890, 519038)], fixed := 11122, parts := [(.listPrice, { steps := [(444890, 10)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 519038, 667335)], fixed := 18537, parts := [(.listPrice, { steps := [(519038, 15)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23" },
   { name := isanName, oecd := .goodsOther, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, fuels := [.petrol, .diesel, .lpg, .cng, .other],
     when := [(.listPrice, 667335, VehicleTax.noBound)], fixed := 40782, parts := [(.listPrice, { steps := [(667335, 17), (1023744, 10)], den := 100 })],
     statute := "LFISAN art. 3 I tarifa (RMF 2025 Anexo 15 A, DOF 30.12.2024 + aclaración DOF 10.1.2025): cuota fija + rate on the excess, less 7 % of the price above 1 023 744.62; art. 8 II exempt to 343 900.23" }]

/-- every ISAN rule of `vs` that selects the vehicle, added (the bands are disjoint) -/
def isanOn (vs : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (vs.filter (·.selects y v)).foldl (fun a t => a + t.amount y v) 0

def isanF : Family :=
  { name := "5120 ISAN", covers := [.goodsOther],
    run := fun _ g _ => vehicleTaxCharges isanVeh25 g (firstOnly := true) }

/-- notes of ISAN for the rules `vs` (year `y`) -/
def isanNotes (vs : List VehicleTax) (y : Nat) (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown isanName vs g).isEmpty then ["5120 ISAN: a new car lacks its price before IVA (listPrice) or its fuel (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && v.firstRegYear == y && (v.kind != .car || v.fuel == .electric || v.fuel == .hybrid || v.fuel == .pluginHybrid || v.fuel == .hydrogen)) then ["5120 ISAN: a new vehicle other than a combustion car (camión, motorcycle, electric, hybrid or hydrogen car): LFISAN art. 5 and art. 8 other fractions not read (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && v.firstRegYear == y) then ["5120 ISAN: charged on the price before IVA; the IVA on the ISAN itself is not added (grade C)"] else [])

def families : List Family := [vatF, exciseF, isanF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 31 fr. IV: \"de la manera proporcional y equitativa que dispongan las leyes\" (`mx/law/const_art-031.md`). LIVA art. 41 fr. I (held `mx/law/LIVA.txt`): states in the Sistema Nacional de Coordinación Fiscal agree 'en no mantener impuestos locales o municipales sobre ... Los actos o actividades por los que deba pagarse el impuesto al valor agregado' (lodging excepted); no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: LIVA arts. 1o, 2o-A, 9, 15, 20; LIEPS art. 2o I A), C), D), G), H); LISR art. 9 (30 %); LISR (DOF 01-04-2024) arts. 140, 164, 156, 166, 167; 1.x model (see its summary.json); LISR arts. 119-121, 124 (DOF 01-04-2024))." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "fuel IEPS: the statutory quota is charged; the weekly fiscal-stimulus decrees (DOF) that reduce it in 2025 are not modelled (upper bound)"
  ++ when (g.consumption.any fun s => s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) "IEPS by alcoholic strength read per good (wine ≤ 14°, spirits > 20°); flavoured drinks taken as containing added sugar"
  ++ when (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes || s.good == .tobaccoOther) "IEPS ad valorem base read from the consumer price net of IVA and IEPS (statute: the producer's or importer's sale value): upper bound"
  ++ when (!g.consumption.isEmpty) "ISN, predial and other CDMX taxes are not inside the basket model"
  ++ isanNotes isanVeh25 2025 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1160 } == 160
#guard vat.embedded { good := .food, amount := 1160 } == 0
-- 20 cigarettes: $0.6445 each = 12.89, plus 160 % of the price before IEPS and IVA
#guard (lines.find? (·.good == .cigarettes)).get!.specific { good := .cigarettes, amount := 100, quantity := 20000 } == 12
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 2400, quantity := 100000 } == 719

-- 2025 fix guards (builder 5): ISAN 2025 (each part rounded down to the peso, as the kernel's VehicleTax). 300 000: exempt (art. 8 II); 360 000: 2 % = 7 200, half 3 600; 440 000:
-- 7 415 + 5 % x 69 259 = 10 877.95, 10 877; 500 000: 11 122 + 10 % x 55 110 = 16 633; 600 000: 18 537 + 15 % x 80 962 = 30 681;
-- 1 200 000: 40 782 + 17 % x 356 409 + 10 % x 176 256 = 118 997 (statute: 131 334.54 - 12 337.88 = 118 996.66);
-- electric car: not selected (grade C note); a car first registered in 2024: not selected
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 300000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 0
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 360000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 3600
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 440000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 10877
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 500000, fuel := .diesel, firstRegYear := 2025, newReg := true } == 16633
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 600000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 30681
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 1200000, fuel := .petrol, firstRegYear := 2025, newReg := true } == 118997
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 600000, fuel := .electric, firstRegYear := 2025, newReg := true } == 0
#guard isanOn isanVeh25 2025 { kind := "car", listPrice := 600000, fuel := .petrol, firstRegYear := 2024, newReg := true } == 0

end MxGlobal.Consumption
