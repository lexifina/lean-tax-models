import PyGlobal.Pit
import TaxKernel.Global2

/-!
# Paraguay 2025: IVA (5111); ISC (5121) unsupported

Source: Ley N° 6380/19 "De modernización y simplificación del sistema tributario nacional", DNIT portal text
(the act as enacted; later amendments not checked).
* **art. 90**: 5 % for a) rent of housing, c) the family basket (rice, pasta, vegetable oil, yerba mate, milk, eggs,
  flour, iodised salt), d), e) agricultural, horticultural, fruit and livestock products, f) "medicamentos de uso
  humano"; "g) 10% (diez por ciento) para todos los demás casos". art. 93: prices are quoted "con el IVA incluido".
* **art. 100** exonerations: 1 d) "Libros y periódicos"; i) "Los combustibles derivados del petróleo, incluidos los
  biocombustibles"; 3 a), d) interest and bank deposits; f) education; h) urban and interurban public passenger
  transport.
* **ISC, arts. 112-120**: the tables give "Tasa Máxima en %"; the rates in force are fixed by the executive (art. 120,
  decrees not read): unsupported.
-/

namespace PyGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1000, reduced := 500,
    classOf := fun gd => match gd with
      | .food | .medicines | .rent => .reduced
      | .books | .newspapers | .petrol | .diesel | .financial | .education | .transport => .exempt
      | _ => .standard }

def vatStatute : String := "Ley 6380/19 art. 90 (10 %; 5 % a), c)-f)), art. 100 1 d), i), 3 a), d), f), h)"

def vatF : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (research entry 3): ISC (Ley 6380/2019 arts. 112-131) at the rates the
executive fixed: Decreto 3109/2019 Anexo art. 8 as replaced by Decreto 8878/2023 art. 1 (tobacco 22 %) and art. 9
(drinks: beer and cider to 0,5 % vol 8 %, 0,5-10 % vol 9 %; 10-30 % vol 11 %; above 30 % vol 11 %). The base is read
as the price before ISC and IVA (Ley 6380 art. 112: ex-factory price or customs value), IVA 10 % on the ISC-inclusive
price (decree texts partly OCR). Not modelled: non-alcoholic drinks (rate by sugar content), wine and spirits to
10 % vol, beer without its strength, fuels (temporary base decrees), the goods of art. 10. -/
def iscR (g : Good) (lo hi bp : Int) (what : String) : ExciseRule :=
  { good := g, name := "Impuesto Selectivo al Consumo", adValoremBp := bp, valueBase := .beforeTax, vatBp := 1000, minAbvBp := lo, maxAbvBp := hi,
    statute := s!"Ley 6380/2019 arts. 115-116; Decreto 3109/2019 Anexo {what}: {bp / 100} % (base before ISC and IVA)" }
def iscRules : List ExciseRule :=
  [iscR .cigarettes (-1) 100000 2200 "art. 8 (Decreto 8878/2023 art. 1), cigarrillos", iscR .tobaccoOther (-1) 100000 2200 "art. 8 (Decreto 8878/2023 art. 1), tabacos",
   iscR .beer 0 50 800 "art. 9, cerveza y sidra hasta 0,5 % vol", iscR .beer 50 1000 900 "art. 9, cerveza y sidra de 0,5 a 10 % vol",
   iscR .beer 1000 3000 1100 "art. 9, de 10 a 30 % vol", iscR .wine 1000 3000 1100 "art. 9, de 10 a 30 % vol", iscR .spirits 1000 3000 1100 "art. 9, de 10 a 30 % vol",
   iscR .beer 3000 100000 1100 "art. 9, más de 30 % vol", iscR .wine 3000 100000 1100 "art. 9, más de 30 % vol", iscR .spirits 3000 100000 1100 "art. 9, más de 30 % vol"]
/-- Ley6380/2019 art112 and Decree3109/2019 Annex art3: the certified
factory base excludes ISC and IVA. Rates: Annex arts8-9, tobacco as amended
by Decree8878/2023 art1. Source: https://www.dnit.gov.py/
`statutoryExciseValue` supplies the legally determined base directly. -/
def iscCharges25 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    let rs := if x.sub == "statutoryExciseValue" && !x.imported then
        iscRules.map fun r => { r with valueBase := .retail, vatBp := 0 }
      else iscRules
    ((rs.filter fun r => r.appliesTo g.year s x).take 1).map fun r => r.toCharge g.year s x

def iscF : Family :=
  { name := "5121 Impuesto Selectivo al Consumo", covers := [.excise],
    run := fun _ g _ => if g.year == 2025 then iscCharges25 g
      else exciseRuleCharges iscRules g (firstOnly := true) }
def iscDue (s : Spend) : List Int := (iscRules.filter (·.appliesTo 2025 s {})).map (·.dutyOn s {})

def families : List Family := [vatF, iscF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G): Constitución art. 179: \"Todo tributo, cualquiera sea su naturaleza o denominación, será establecido exclusivamente por la ley\". no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: Ley 6380/19 arts. 85-100; Ley 6380/19 art. 21 (10 %); Ley 6380/19 art. 43 2 (IDU 15 %, non-resident); 1.x model (see its summary.json); Ley 6380/2019 arts. 53, 56, 59, 60; Ley 98/1992 (not read))." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .nonAlcoholic || s.good == .petrol || s.good == .diesel || ((s.good == .wine || s.good == .spirits) && s.abvBp ≤ 1000) || (s.good == .beer && s.abvBp == 0)) "ISC (Ley 6380/2019 arts. 112-131): non-alcoholic drinks (rate by sugar content), fuels (temporary base decrees), wine and spirits to 10 % vol and beer without its strength not charged (incomplete)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "ISC on tobacco and alcoholic drinks: base read as the price before ISC and IVA (Ley 6380 art. 112); Decreto 3109/2019 rates partly"
  ++ when (!g.consumption.isEmpty) "food read as the 5 % basket and fresh produce of art. 90 c)-e); other food is at 10 %"

#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1050 } == 50
#guard vat.embedded { good := .petrol, amount := 1100 } == 0

-- 2025 fix guards: prices that hold exactly 10 000 before ISC and IVA; wine at 8 % vol is not charged
#guard iscDue { good := .cigarettes, amount := 13420, quantity := 1000000 } == [2200]
#guard iscDue { good := .beer, amount := 11990, quantity := 1000000, abvBp := 500 } == [900]
#guard iscDue { good := .beer, amount := 11880, quantity := 1000000, abvBp := 40 } == [800]
#guard iscDue { good := .spirits, amount := 12210, quantity := 1000000, abvBp := 4000 } == [1100]
#guard iscDue { good := .wine, amount := 12210, quantity := 1000000, abvBp := 1250 } == [1100]
#guard iscDue { good := .wine, amount := 12000, quantity := 1000000, abvBp := 800 } == []

end PyGlobal.Consumption
