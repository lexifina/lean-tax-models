import UyGlobal.Sub
import UyGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Uruguay 2025: IVA (5111); IMESI (5121) unsupported

Source: Texto Ordenado 1996 (DGI), "Documento actualizado durante su vigencia", i.e. until the T.O. 2023 approved on
04/04/2024 (`world/B12-latin-america/uy/src/to1996.txt`). The T.O. 2023 on IMPO needs a subscription: the 2024-2025
state was not read (grade B).
* **Título 10 art. 16**: "A) Básica del 22% (veintidós por ciento). B) Mínima del 10% (diez por ciento)".
* **art. 18** (tasa mínima): A) bread, fresh meat and fish, oils, rice, flour, pasta, salt, sugar, yerba, coffee, tea
  (the basket's food line read as these: 10 %); B) "Medicamentos y especialidades farmacéuticas"; C) hotel lodging;
  D) health services outside employment.
* **art. 19** (exonerations): 1) E) "Combustibles derivados del petróleo, excepto fueloil y gasoil" (petrol exempt,
  diesel taxed); H) "Diarios, periódicos, revistas, libros"; I) basic family water supply; 2) A), E) interest and
  banking operations; C) "Arrendamientos de inmuebles"; D), M) insurance against fire, death, old age.
* **IMESI (Título 11)**: rates fixed by the executive within statutory maxima (decrees not read): unsupported.
-/

namespace UyGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon UyGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 2200, reduced := 1000,
    classOf := fun gd => match gd with
      | .food | .medicines | .hotels | .health => .reduced
      | .petrol | .books | .newspapers | .water | .financial | .rent | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "T.O. 1996 Título 10 arts. 16, 18, 19"

def vatF : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (builder 5, research c2025/uy.json entry 3): IMESI on electricity. Decreto 96/990 art. 31 'Fíjase en el 10%
la tasa del impuesto para la enajenación de energía eléctrica' (IMPO updated text, original redaction, read 2026-11-22;
T.O. 1996 Título 11 art. 1 num. 10). The base is read as the sale price before IMESI and IVA, IVA 22 % on the
IMESI-inclusive price (B). Drinks and tobacco (precios fictos set by DGI, not read), fuels (monthly amounts), vehicles,
cosmetics and lubricants: C. -/
def imesiRules : List ExciseRule :=
  [{ good := .electricity, name := "IMESI (energía eléctrica)", adValoremBp := 1000, valueBase := .beforeTax, vatBp := 2200,
     statute := "T.O. 1996 Título 11 art. 1 num. 10; Decreto 96/990 art. 31: 10 % on the sale of electricity (base read as the price before IMESI and IVA, B)" }]
/-- Official IMPO Decree96/990 arts19,20,28 and TO1996T11art1num4.
https://www.impo.com.uy/bases/decretos/96-1990
The caller supplies total legally determined fictitious taxable value, not sale proceeds.
Beer23.5%, cigarettes70%; distilled beverages80% plus1.5% of that tax.
Official current decree amendment notes are2003/2005; ordinary wine and value formation remain open. -/
def imesiQualified2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  (consumptionX g).filterMap fun (s,x) =>
    if UyGlobal.UySub.ofText x.sub != UyGlobal.UySub.«statutoryExciseValue» || s.amount < 0 then none else
    let bp : Option Int :=
      if s.good == .cigarettes then some 7000 else
      if s.abvBp > 0 && s.abvBp <= 10000 then
        if s.good == .beer then some 2350 else if s.good == .spirits then some 8120 else none
      else none
    bp.map fun r => charge .excise "IMESI: statutory reference value" s.amount id
      (fun v => divR .down (v*r) 10000)
      (event := "first taxable sale") (bearer := .consumer)
      (statute := "Decree96/990 arts19,20,28:beer23.5%,spirits80%,cigarettes70%;TO1996T11art1num4:additional1.5%ofspiritstax; totalfictitiousbase supplied")

def imesiF : Family := { name := "5121 Impuesto Específico Interno (IMESI)", covers := [.excise], run := fun _ g _ => exciseRuleCharges imesiRules g ++ imesiQualified2025 g }

def families : List Family := [vatF, imesiF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic || s.good == .petrol || s.good == .diesel) "IMESI: qualified2025 statutoryExciseValue supports beer,distilledbeverages,cigarettes; ordinarywine, currentfictitiousprice formation andunqualifiedretailconversion remain unpriced"
  ++ when (g.consumption.any fun s => s.good == .education || s.good == .transport) "education and passenger transport: exonerations not identified in art. 19 as read (subjective exemptions of Título 3 institutions not modelled): taxed at 22 %"
  ++ when (g.consumption.any fun s => s.good == .electricity) "IMESI energía eléctrica 10 %: base read as the sale price before IMESI and IVA (grade B)"
  ++ when (!g.consumption.isEmpty) "food read as the basic foods of Título 10 art. 18 A) (10 %); other food is at 22 %"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1220 } == 220
#guard vat.embedded { good := .food, amount := 1100 } == 100
#guard vat.embedded { good := .rent, amount := 1220 } == 0

-- 2025 fix guards (builder 5): electricity bill 13 420 = 10 000 + 10 % IMESI + 22 % IVA; 1 320 rounds down at each step
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard imesiRules.map (fun e => e.dutyOn { good := .electricity, amount := 13420, quantity := 1000000 } {}) == [1000]
#guard imesiRules.map (fun e => e.dutyOn { good := .electricity, amount := 1320, quantity := 100000 } {}) == [98]

-- O6C pins (13 Dec 2026). T.O. 1996 Título 10 art. 18: IVA basic rate 22 %, minimum rate 10 %; IMESI electricity
-- 10 % (T.O. 1996 Título 11 art. 1 num. 10; Decreto 96/990 art. 31).
-- provenance: statute (T.O. 1996 Tít. 10 art. 18 «22%»: 123457 * 22/122 = 22262.7 -> 22262 rounded down)
#guard vat.embedded { good := .clothing, amount := 123457 } == 22262
-- provenance: statute (T.O. 1996 Tít. 10 art. 18 tasa mínima «10%»: 123457 * 10/110 = 11223.4 -> 11223)
#guard vat.embedded { good := .food, amount := 123457 } == 11223
-- provenance: statute (Decreto 96/990 art. 31 «10%», IVA 22 % on top: 1234567/1.22 = 1011940; /1.10 = 919945; 10 % = 91994)
#guard imesiRules.map (fun e => e.dutyOn { good := .electricity, amount := 1234567, quantity := 1000000 } {}) == [91994]

/- "Uruguayan VAT is levied at a general rate of 22%"; "subject to a reduced 10% VAT rate" (PwC Uruguay, Corporate - Other taxes, last reviewed 02 Sep 2026). Rates only; the class lists are not checked here. 6,100 * 22/122 = 1,100; 5,500 * 10/110 = 500. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Uruguay, 2026)
#guard vat.embedded { good := .clothing, amount := 6100 } == 1100
#guard vat.embedded { good := .food, amount := 5500 } == 500

end UyGlobal.Consumption
