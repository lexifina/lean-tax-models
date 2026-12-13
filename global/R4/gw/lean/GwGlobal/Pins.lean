import GwGlobal.Y2026.Model
import GwTax.Basic

/-!
# GwGlobal: exact-value tests pinning the 2026 literals (O7B, ltm-o7b step 2)

Each expected value is worked out by hand from the quoted text; none is the model's own output.
-/

namespace GwGlobal.Pins
open TaxKernel TaxKernel.Global

/- Código do IVA (Lei n.º 4/2022) art. 18.º n.º 1 (law/gw_cci_kontaktu_consolidation_20261126.txt line 4068-4069):
«a) Para as importações, transmissões de bens e prestações de serviços constantes do Anexo I ao presente Código, a taxa
10%; b) Para as restantes importações, transmissões de bens e prestações de serviços, a taxa de 19%». In bp: 1900, 1000. -/
-- provenance: statute (Código do IVA art. 18.º n.º 1 a)-b), 10 % and 19 %)
#guard GwGlobal.vatX.standard == 1900 && GwGlobal.vatX.reduced == 1000 && GwGlobal.Y2026.vatX26.standard == 1900 && GwGlobal.Y2026.vatX26.reduced == 1000

/- Código da CPU art. 27.º (Lei n.º 03/2015 art. 14.º; consolidation lines 1763-1764): «a. Rendimento colectável excedente
a 600.000 FCFA e não superior a 1.200.000 FCFA ......15%; b. Rendimento colectável excedente a 1.200.000 FCFA .....18%»,
with the Despacho 085/MEF/2016 n.º 13 parcelas (annual 90.000 / 126.000) quoted in Y2026/Model.lean.
annualValue 650.000: 15 % x 650.000 = 97.500 - 90.000 = 7.500.
annualValue 987.654: 15 % x 987.654 = 148.148,1 -> 148.148 - 90.000 = 58.148.
annualValue 2.345.678: 18 % x 2.345.678 = 422.222,04 -> 422.222 - 126.000 = 296.222.
(A +1 change of 600.000 or 1.200.000 is not observable: the slices are continuous at both limits, 15 % x 600.000 - 90.000
= 0 and 15 % x 1.200.000 - 90.000 = 18 % x 1.200.000 - 126.000 = 90.000.) -/
def cpuOf (v : Int) : List Int :=
  (GwGlobal.Y2026.cpu26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 50000000, annualValue := v }] } []).map (·.due)
-- provenance: statute (Código da CPU art. 27.º, Lei n.º 03/2015 art. 14.º; Despacho 085/MEF/2016 n.º 13)
#guard cpuOf 650000 == [7500] && cpuOf 987654 == [58148] && cpuOf 2345678 == [296222] && cpuOf 600000 == []

/- Imposto de Selo Especial on a SISA of 1.500 (price 30.000: 5 % = 1.500): 7 % x 1.500 = 105, below the minimum of
4.000 FCFA -> 4.000. Text: the DGCI SISA worksheet (Código do Imposto do Selo tabela art. 50.º) as cited in the model's
statute string («7 % of the SISA, minimum 4.000 FCFA»); the worksheet itself is not held in law/. -/
-- provenance: official-example (DGCI SISA worksheet as cited in Y2026/Model.lean sisa26; not held in law/)
#guard ((GwGlobal.Y2026.sisa26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 30000 }] } []).map (·.due)) == [1500, 4000]

/- OGE 2026 (Lei do Orçamento 2026) art. 12 n.º 3-4 monthly IDPC (law/gw_oge2026_art12_idpc_ocr.txt), annual income spread
over 12 equal months:
wages 4.806.012 / 12 = 400.501 -> band 400.501-750.000: 10.000 x 12 = 120.000;
self-employment 9.000.012 / 12 = 750.001 -> band 750.001-1.100.000: 15.000 x 12 = 180.000;
pension 6.000.012 / 12 = 500.001 -> pension band 500.001-1.000.000: 2.000 x 12 = 24.000. -/
-- provenance: statute (Lei do Orçamento 2026 art. 12 n.º 3-4, monthly amounts)
#guard ((GwGlobal.Y2026.idpcF.run [] (GwGlobal.Y2026.gI [{ wages := 4806012, selfEmployment := 9000012, pension := 6000012 }]) []).map (·.due)) == [120000, 180000, 24000]

/- CIP art. 27.º n.º 1 (Lei 1/2022 art. 12) monthly column, 12 monthly payments (11 equal, the last with the remainder):
wages 9.876.543: q = 823.045 (12 x 823.045 = 9.876.540), last = 9.876.543 - 11 x 823.045 = 823.048; band 750.001-1.100.000:
16 %, parcela 36.927. 16 % x 823.045 = 131.687,2 - 36.927 = 94.760,2 -> 94.760; 16 % x 823.048 = 131.687,68 - 36.927 =
94.760,68 -> 94.760. Total 12 x 94.760 = 1.137.120. -/
-- provenance: statute (CIP art. 27.º n.º 1, Lei n.º 1/2022 art. 12, monthly column)
#guard GwTax.wageTax 9876543 == 1137120

/- Código do Imposto de Capitais art. 22.º n.º 1 (consolidation line 2500): «d) 15% para os demais casos previstos no
artigo 1º do presente código»: dividends 1.234.567 x 15 % = 185.185,05 -> 185.185.
Decreto-Lei n.º 5/86 art. 84.º n.º 1 as quoted in GwTax/Basic.lean («8% ao trabalhador»): wages 3.456.789 x 8 % =
276.543,12 -> 276.543. -/
-- provenance: statute (Código do Imposto de Capitais art. 22.º n.º 1 d); Decreto-Lei n.º 5/86 art. 84.º n.º 1)
#guard (GwTax.out { id := "t", adults := [{ wages := 0 }], dividends := 1234567 }).incomeTax == 185185
#guard (GwTax.out { id := "t", adults := [{ wages := 3456789 }] }).employeeSocial == 276543

/- The twelfth payment carries the remainder (CIP art. 27.º n.º 1 monthly column): wages 4.806.011 = 12 x 400.500 + 11;
q = 400.500, last = 4.806.011 - 11 x 400.500 = 400.511. f(400.500) = 12 % x 400.500 - 13.917 = 48.060 - 13.917 = 34.143;
f(400.511) = 14 % x 400.511 - 21.927 = 56.071,54 - 21.927 = 34.144,54 -> 34.144. Total 11 x 34.143 + 34.144 = 375.573 + 34.144 = 409.717. -/
-- provenance: statute (CIP art. 27.º n.º 1, Lei n.º 1/2022 art. 12, monthly column; 12 monthly payments)
#guard GwTax.wageTax 4806011 == 409717

end GwGlobal.Pins
