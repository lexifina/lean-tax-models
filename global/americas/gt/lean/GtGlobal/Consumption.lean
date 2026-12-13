import GtGlobal.Sub
import GtGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Guatemala 2025: Impuesto al Valor Agregado (5111); fuel and drinks distribution taxes (5121)

Sources: Decreto 32-2001 del Congreso (Diario de Centro América, 2001), Congreso PDF via an archived copy (capture 2025-08-12;
`gt/law/decreto_32_2001.pdf`, scanned: OCR `decreto_32_2001.ocr.txt`; ARCHIVE_INDEX.tsv); Decreto 10-2012 Libro III
(the 1.x builder's copy `world/B12-latin-america/gt/src/d10_2012.txt`), which reforms arts. 3, 8, 16, 23, 24, 29, 55-57
of the Ley del IVA but not art. 10 or art. 7. The consolidated Ley del IVA (Decreto 27-92) was not reached (SAT portal
403; the Congreso 27-92 capture holds one page): grade B.
* **Art. 10** as reformed by Decreto 32-2001 art. 1: taxpayers "pagarán el impuesto con una tarifa del doce por ciento
  (12%) sobre la base imponible. La tarifa del impuesto en todos los casos deberá estar incluida en el precio de venta"
  (single rate). In force from publication (art. 3).
* The art. 7 exemptions (education, interest, rent of dwellings, cooperatives and the like) and the pequeño contribuyente
  regime (Decreto 10-2012) are not held: every good is charged at 12 % (upper bound, flagged).

**Specific taxes (pass 12, grade A):**
* **Fuels: Decreto 38-92 art. 12 "A"**, added by **Decreto 11-2003 art. 5** (`gt/law/reforma_ley_alcoholes_scp.pdf`,
  scp.gob.gt copy of the decree): "tasas específicas, por galón americano de 3.785 litros: Gasolina superior Q. 4.70,
  Gasolina regular Q. 4.60 ... Diesel y gas oil Q. 1.30". Per litre: 4.60 / 3.785 and 1.30 / 3.785. Petrol is read as
  gasolina regular (superior Q 4.70 flagged). Later amendments of art. 12 "A" not identified (Decreto 10-2012 and 4-2012
  do not touch it: checked by grep); a temporary suspension decree for 2025 not found.
* **Drinks: Decreto 21-2004** (`gt/law/d21_2004_alcohol_scp.pdf`, scp.gob.gt): art. 9 base = "el precio de venta al
  consumidor final sugerido por el fabricante o el importador ... sin incluir en dicho precio, el Impuesto al Valor
  Agregado, ni el impuesto a la distribución" - the consumer amount net of both, as the kernel line reads it; art. 10
  cervezas 6 %, art. 11 vinos 7.5 %, art. 15 bebidas alcohólicas destiladas 8.5 %. The suggested price is taken equal to
  the price paid (flagged). Decreto 4-2012 Libro VII reforms only the tobacco law (61-77), not 21-2004.
* **Tobacco (Decreto 61-77 art. 27)**: only the Decreto 4-2012 art. 69 reform of the second paragraph is held (base not
  less than 75 % of the suggested price net of IVA and the specific tax); the rate paragraph is not held: grade C.
-/

namespace GtGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon GtGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1200,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ley del IVA (Decreto 27-92) art. 10 as reformed by Decreto 32-2001 art. 1: 12 %, included in the price"

def vatF : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

def lines : List ExLine :=
  [{ good := .petrol, name := "Impuesto a la distribución de combustibles (gasolina regular)", num := 460000, den := 378500, statute := "Decreto 38-92 art. 12 A (Decreto 11-2003 art. 5): Q 4.60 per US gallon of 3.785 litres" },
    { good := .diesel, name := "Impuesto a la distribución de combustibles (diésel)", num := 130000, den := 378500, statute := "Decreto 38-92 art. 12 A (Decreto 11-2003 art. 5): Q 1.30 per US gallon of 3.785 litres" },
    { good := .beer, name := "Impuesto a la distribución de cervezas", advBp := 600, vatBp := 1200, statute := "Decreto 21-2004 arts. 9, 10 (6 % of the suggested consumer price net of IVA and the tax)" },
    { good := .wine, name := "Impuesto a la distribución de vinos", advBp := 750, vatBp := 1200, statute := "Decreto 21-2004 arts. 9, 11 (7.5 %)" },
    { good := .spirits, name := "Impuesto a la distribución de bebidas alcohólicas destiladas", advBp := 850, vatBp := 1200, statute := "Decreto 21-2004 arts. 9, 15 (8.5 %)" },
    { good := .cigarettes, name := "Impuesto sobre tabacos y sus productos (cigarrillos)", advBp := 7500, vatBp := 1200, statute := "Decreto 61-77 art. 22 (Decreto 65-79 art. 1): 100 % of the ex-factory price without tax; art. 27 (Decreto 4-2012 art. 69): the base not less than 75 % of the suggested consumer price net of IVA and the tax: that floor charged (lower bound, B; 2025 fix, builder 5)" }]

/-- Decreto21-2004 arts4,9-16: declared suggested consumer value excludes IVA and distribution tax.
Official primary copy: https://scp.gob.gt/wp-content/uploads/2024/03/LEY-DEL-IMPUESTO-SOBRE-LA-DISTRIBUCION-DE-BEBIDAS-ALCOHOLICAS-DESTILADAS-CERVEZAS-Y-OTRAS-BEBIDAS-FERMENTAS.pdf .
The named relief categories establish actual export or the signed international-organisation treaty exemption.
Decreto11-2003 art5 / Decreto38-92 art12A: explicit regular and superior motor spirit. -/
def declaredDuty2025 (s : Spend) (x : SpendX) : Option Int :=
  let beverage := [Good.beer, .wine, .spirits].contains s.good
  if beverage && (GtGlobal.GtSub.ofText x.sub == GtGlobal.GtSub.«actualExport» ||
      (GtGlobal.GtSub.ofText x.sub == GtGlobal.GtSub.«treatyOrganisationImport» && x.imported)) then some 0
  else if GtGlobal.GtSub.ofText x.sub == GtGlobal.GtSub.«declaredSuggestedValue» && beverage && s.amount >= 0 then
    let rate := if s.good == .beer then 600 else if s.good == .wine then 750 else 850
    some (divR .down (s.amount * rate) 10000)
  else if GtGlobal.GtSub.ofText x.sub == GtGlobal.GtSub.«declaredSuggestedMixedValue» && s.good == .spirits && s.amount >= 0 then
    some (divR .down (s.amount * 750) 10000)
  else if s.good == .petrol && [GtGlobal.GtSub.«regular», GtGlobal.GtSub.«superior»].contains (GtGlobal.GtSub.ofText x.sub) then
    some (divR .down (pos s.quantity * (if GtGlobal.GtSub.ofText x.sub == GtGlobal.GtSub.«regular» then 460 else 470)) 378500)
  else none

def exciseF : Family :=
  { name := "5121 excises", covers := [.excise],
    run := fun _ g _ => (consumptionX g).flatMap fun (s, x) =>
      match (if g.year == 2025 || g.year == 2026 then declaredDuty2025 s x else none) with
      | some due => [charge .excise "Impuesto a la distribucion (categoria declarada)" s.amount id
          (fun _ => due) (bearer := .consumer)
          (statute := "Decreto21-2004 arts4,9-16; Decreto38-92art12A as inserted by Decreto11-2003art5; https://scp.gob.gt/ (official primary copies)")]
      | none => exciseCharges lines [s] }

/-! 2025 fix (builder 5, research c2025/gt.json entry 14, B): impuesto sobre circulación de vehículos terrestres (Decreto
70-94 as reformed by Decreto 10-2012 Libro V, arts. 159-167; SAT consolidated text, an archived copy 2022-07-02): private cars
pay a % of the SAT table value by the model's age, 2 % for the current or next year's model down by 0,2 points a year to
0,2 % from the ninth year, at least Q 220 (art. 11). The SAT table value (approved yearly by the SAT Directorio, not read)
is read as the vehicle's list price and the model year as its first-registration year (B). Not modelled (C): motorcycles,
rental, commercial and other vehicles (specific amounts of arts. 12-17), vessels and aircraft. -/
def gtVehName : String := "Impuesto sobre circulación de vehículos terrestres"
def gtVeh : List VehicleTax :=
  [{ name := gtVehName, kinds := [.car], proRata := false, minAmount := 220,
     parts := [(.listPrice, { steps := [(0, 200)], den := 10000 })],
     ageFactors := [(0, 10000), (1, 9000), (2, 8000), (3, 7000), (4, 6000), (5, 5000), (6, 4000), (7, 3000), (8, 2000), (9, 1000)],
     statute := "Decreto 70-94 arts. 10-11 (Decreto 10-2012 arts. 159-160): 2 % of the SAT table value for the current model year, 0,2 points less per year of age to 0,2 %, minimum Q 220 (table value read as the list price, B)" }]
def vehF : Family :=
  { name := "5200 Impuesto sobre circulación de vehículos", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges gtVeh g (firstOnly := true) }
def gtVehNotes (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown gtVehName gtVeh g).isEmpty then ["5200 impuesto sobre circulación de vehículos: a car lacks its list price (read as the SAT table value) or first-registration year (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.kind != .car) then ["5200 impuesto sobre circulación de vehículos: vehicles other than private cars (specific amounts of arts. 12-17) not modelled (grade C)"] else [])
def gtAmt (v : Vehicle) : Int :=
  match gtVeh.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

def families : List Family := [vatF, exciseF, vehF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 239: \"Corresponde con exclusividad al Congreso de la República, decretar impuestos ordinarios y extraordinarios\" (`gt/law/const_art-239.md`). no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: Ley del IVA (Decreto 27-92) art. 10 (Decreto 32-2001 art. 1); Decreto 38-92 art. 12 A (Decreto 11-2003 art. 5); Decreto 21-2004 arts. 9-17; Decreto 10-2012 art. 36 (25 %); Decreto 10-2012 Libro I Título V arts. 97-99, 103-105 (art. 104 num. 1 d. repealed by Decreto 19-2013 art. 28); 1.x model (see its summary.json))." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  gtVehNotes g ++
  when (g.consumption.any fun s => s.good == .education || s.good == .financial || s.good == .rent || s.good == .health || s.good == .insurance || s.good == .transport || s.good == .medicines) "art. 7 exemptions of the Ley del IVA (Decreto 27-92) not held: charged at 12 % (upper bound)"
  ++ when (g.consumption.length > 0) "purchases from pequeños contribuyentes (simplified regime, Decreto 10-2012) carry no IVA invoice at 12 %: all spending charged at 12 % (upper bound)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther) "tobacco tax (Decreto 61-77 art. 22): 100 % of the ex-factory price (not an input): the art. 27 floor (75 % of the suggested price net of IVA and the tax) is charged on cigarettes, a lower bound (B); other tobacco products not modelled (C)"
  ++ when (g.consumption.any fun s => s.good == .petrol) "petrol read as gasolina regular (Q 4.60/gal; superior Q 4.70)"
  ++ when (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .spirits) "drinks: the suggested consumer price (art. 9) taken equal to the price paid; sparkling wine, vermouth, cider, mixed drinks (all 7.5 %) read as wine"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1120 } == 120
-- 2025 fix guards (builder 5): cigarettes at 1 960 = 1 000 + 750 floor tax + 12 % IVA; circulation tax by model age
#guard (exciseCharges (lines.filter (·.good == .cigarettes)) [{ good := .cigarettes, amount := 1960, quantity := 20000 }]).map (·.due) == [750]
#guard gtAmt { kind := "car", fuel := .petrol, listPrice := 100000, firstRegYear := 2025 } == 2000
#guard gtAmt { kind := "car", fuel := .petrol, listPrice := 100000, firstRegYear := 2020 } == 1000
#guard gtAmt { kind := "car", fuel := .petrol, listPrice := 100000, firstRegYear := 2010 } == 220
#guard gtAmt { kind := "motorcycle", fuel := .petrol, listPrice := 20000, firstRegYear := 2025 } == -1
#guard vat.embedded { good := .food, amount := 1120 } == 120
#guard vat.standard == 1200
-- 100 litres of regular petrol: 100 x 4.60 / 3.785 = 121.53
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 3000, quantity := 100000 } == 121
-- 100 litres of diesel: 100 x 1.30 / 3.785 = 34.35
#guard (lines.find? (·.good == .diesel)).get!.duty { good := .diesel, amount := 2500, quantity := 100000 } == 34
-- beer Q 1,120 paid: net of IVA 1,000, net of the tax 1,000 / 1.06 = 943, 6 % = 56.6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines.find? (·.good == .beer)).get!.duty { good := .beer, amount := 1120 } == 56

/- hand arithmetic (Decreto 38-92 art. 12 A as added by Decreto 11-2003 art. 5: Q 4.60 regular, Q 4.70 superior, Q 1.30
diesel per US gallon of 3.785 l): 987 654.321 l: regular 987654321 x 460000 / (378500 x 1000) = 1 200 319.9 -> 1 200 319;
diesel x 130000 / 378 500 000 = 339 220.6 -> 339 220; declared superior 987654321 x 470 / 378500 = 1 226 413.4 -> 1 226 413 -/
-- provenance: independent (statute figures as quoted in the model docstring; Decreto 11-2003 art. 5 text not held in law/)
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 0, quantity := 987654321 } == 1200319
#guard (lines.find? (·.good == .diesel)).get!.duty { good := .diesel, amount := 0, quantity := 987654321 } == 339220
#guard declaredDuty2025 { good := .petrol, amount := 0, quantity := 987654321 } { sub := "regular" } == some 1200319
#guard declaredDuty2025 { good := .petrol, amount := 0, quantity := 987654321 } { sub := "superior" } == some 1226413
/- hand arithmetic (Decreto 21-2004 art. 9 base net of IVA 12 % and of the tax; arts. 10, 11, 15: 6 %, 7.5 %, 8.5 %):
paid 12 345 678: net of IVA 12345678 x 10000 / 11200 = 11 022 926; beer 11022926 / 1.06 = 10 398 986, x 6 % = 623 939;
wine / 1.075 = 10 253 884, x 7.5 % = 769 041; spirits / 1.085 = 10 159 378, x 8.5 % = 863 547 (all floor) -/
-- provenance: statute (Decreto 21-2004 arts. 9, 10, 11, 15: "seis por ciento (6%)", "siete punto cinco por ciento (7.5%)", "ocho punto cinco por ciento (8.5%)")
#guard (lines.find? (·.good == .beer)).get!.duty { good := .beer, amount := 12345678 } == 623939
#guard (lines.find? (·.good == .wine)).get!.duty { good := .wine, amount := 12345678 } == 769041
#guard (lines.find? (·.good == .spirits)).get!.duty { good := .spirits, amount := 12345678 } == 863547
/- hand arithmetic (declared suggested value 1 234 567 net of IVA and the tax): beer x 6 % = 74 074.02 -> 74 074;
wine x 7.5 % = 92 592.5 -> 92 592; spirits x 8.5 % = 104 938.2 -> 104 938; mixed spirits x 7.5 % = 92 592 -/
-- provenance: statute (Decreto 21-2004 arts. 9-12, 15)
#guard declaredDuty2025 { good := .beer, amount := 1234567 } { sub := "declaredSuggestedValue" } == some 74074
#guard declaredDuty2025 { good := .wine, amount := 1234567 } { sub := "declaredSuggestedValue" } == some 92592
#guard declaredDuty2025 { good := .spirits, amount := 1234567 } { sub := "declaredSuggestedValue" } == some 104938
#guard declaredDuty2025 { good := .spirits, amount := 1234567 } { sub := "declaredSuggestedMixedValue" } == some 92592

end GtGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/decreto_32_2001.ocr.txt: "00, en el que se acordd la modificacién de tarifas de algunos impuestos, como la del Impuesto al Valor Agregado que se propone incrementar del 10% al 12%, para cumplir con la asignacién sufi", quoted): standard rate 12 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 120,000, and a tax-inclusive price of 1,120,000 holds 120,000
#guard GtGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 120000
#guard GtGlobal.Consumption.vat.embedded { good := .other, amount := 1120000 } == 120000
-- B3 statute tests: end
