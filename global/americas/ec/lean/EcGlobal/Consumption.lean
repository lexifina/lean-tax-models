import EcGlobal.Pit
import TaxKernel.Global2

/-!
# Ecuador 2025: IVA (5111); ICE (5121) unsupported

Source: Ley de Régimen Tributario Interno, SRI consolidation "Última reforma: 24 de octubre de 2025"
which carries every 2024-2025 amendment note.
* **art. 65**: "La tarifa del impuesto al valor agregado es del 13%" … "En ningún caso la tarifa podrá ser inferior al
  13% ni mayor al 15%"; note: "Decreto Ejecutivo No. 470, publicado en Registro Oficial Suplemento 700 de 10 de
  Diciembre del 2024 … se mantiene la modificación de la tarifa general … del 13% al 15% para el año 2025": 15 %.
* **art. 55** (tarifa cero, goods): 1-3 food in its natural state, milk, bread, sugar, oils and listed staples (the
  basket's food line is read as these: processed food is taxed, flagged); 6 medicines; 7 "Papel bond, papel periódico
  y libros"; 11 "Energía Eléctrica".
* **art. 56** (tarifa cero, services): 1 passenger transport; 2 health; 3 rent of housing; 4 water, sewerage; 5
  education. (Num. 11, financial services, derogated by DLE 742 of 2023: their present treatment not read.)
* **ICE, art. 82**: the Grupo I ad valorem table is "ver Registro Oficial Suplemento 111 de 31 de diciembre de 2019,
  página 17" (not in the text) and the specific rates for cigarettes and alcohol are adjusted every year (art. 82,
  Disposición: "ajustada anualmente"): unsupported.
-/

namespace EcGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon EcGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1500,
    classOf := fun gd => match gd with
      | .food | .medicines | .books | .newspapers | .electricity | .water | .transport | .health | .rent | .education => .zero
      | .financial | .insurance => .exempt
      | _ => .standard }

def vatStatute : String := "LRTI art. 65 (15 % for 2025, D.E. 470), art. 55 num. 1-3, 6, 7, 11, art. 56 num. 1-5"

def vatF : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (research entry 3): ICE specific tariffs of LRTI art. 82, indexed each December by SRI
resolution from the November CPI. 2025 (Resolucion NAC-DGERCGC24-00000043, text not read: values from a secondary source,
consistent with the 2026 values divided by the recited CPI factor 1,0105347; B): cigarettes USD 0,16 each; alcohol and
alcoholic drinks USD 10,30, industrial beer 13,48, craft beer (sub "craft") 1,54 per litre of pure alcohol. The ad valorem
part of alcohol above the reference price (Grupo I) is not read: lower bound. Sugared drinks (per 100 g of added sugar
over 25 g per litre) and plastic bags: no proportional sugar rule / no input: incomplete. -/
def iceRules (cig alc beer craft : Int) (src : String) : List ExciseRule :=
  [{ good := .cigarettes, name := "ICE (cigarrillos)", perUnitNum := cig, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ s!": USD 0,{cig} per cigarette" },
   { good := .spirits, name := "ICE (alcohol y bebidas alcoholicas)", onPureAlcohol := true, perUnitNum := alc, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": per litre of pure alcohol (specific part; ad valorem part not modelled)" },
   { good := .wine, name := "ICE (alcohol y bebidas alcoholicas)", onPureAlcohol := true, perUnitNum := alc, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": per litre of pure alcohol (specific part; ad valorem part not modelled)" },
   { good := .beer, sub := "craft", name := "ICE (cerveza artesanal)", onPureAlcohol := true, perUnitNum := craft, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": craft beer per litre of pure alcohol" },
   { good := .beer, name := "ICE (cerveza industrial)", onPureAlcohol := true, perUnitNum := beer, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": industrial beer per litre of pure alcohol (specific part; ad valorem part not modelled)" }]
def ice25 : List ExciseRule := iceRules 16 1030 1348 154 "SRI Res. NAC-DGERCGC24-00000043 (2025; values from a secondary source)"
def iceF (rules : List ExciseRule) : Family :=
  { name := "5121 ICE (tarifas especificas: cigarrillos, alcohol, cerveza)", covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g (firstOnly := true) }
def iceNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer) then ["ICE on alcohol and beer: specific part only (the ad valorem part above the reference price is not read: lower bound); a line without its strength pays nothing"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic || s.good == .tobaccoOther) then ["ICE on sugared drinks (USD 0,18 per 100 g of added sugar over 25 g/l) and other tobacco: not charged (incomplete)"] else [])

def families : List Family := [vatF, iceF ice25]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G): Constitución art. 301: \"Sólo por iniciativa de la Función Ejecutiva y mediante ley sancionada por la Asamblea Nacional se podrá establecer, modificar, exonerar o extinguir impuestos\". no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: LRTI arts. 55, 56, 65; LRTI art. 37 (25 %); LRTI arts. 37, 39, 39.2 num. 4; 1.x model (see its summary.json); LRTI art. innumerado (enajenación de acciones), art. 9 num. 14, 24; IESS Resolución C.D. 515 de 2016, Disposición Transitoria Primera)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  iceNotes g ++
  when (g.consumption.any fun s => s.good == .financial || s.good == .insurance) "financial services and insurance: art. 56 num. 11 derogated (2023), present treatment not read: not charged"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) "ICE (LRTI art. 82): Grupo I table published only in R.O. S. 111 (2019) and specific rates adjusted yearly: not charged"
  ++ when (!g.consumption.isEmpty) "food read as natural/basic food (art. 55 num. 1-3, zero); processed food not on the list is taxed at 15 %"

#guard vat.embedded { good := .clothing, amount := 1150 } == 150
#guard vat.embedded { good := .food, amount := 1150 } == 0
#guard vat.embedded { good := .education, amount := 1150 } == 0

-- 2025 fix guards: 100 cigarettes x 0,16 = 16; 100 l of spirits at 40 % = 40 l x 10,30 = 412; 1 000 l of beer
-- at 5 % = 50 l: industrial x 13,48 = 674, craft x 1,54 = 77
#guard (ice25[0]!).dutyOn { good := .cigarettes, amount := 50, quantity := 100000 } {} == 16
#guard (ice25[1]!).dutyOn { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } {} == 412
#guard (ice25[4]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 674
#guard (ice25[3]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 77

end EcGlobal.Consumption
