import HnGlobal.Model
import HnGlobal.Y2026.Model
import HnGlobal.Owner2026
import HnGlobal.MF
import HnGlobal.CxeConcepts

/-! # HN pins (O8b): exact-value tests of literal sites (expected values from the statute and hand arithmetic) -/

namespace HnGlobal.PinsO8b
open Lean TaxKernel TaxKernel.Global HnGlobal

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: statute (LISR consolidado SAR-07-2025, hn/law sha256 168f06c14e9cbeb4, art. 10: «impuesto único del 10% (diez por»: gain 2,345,678 - 1,111,111 = 1,234,567 x 10 % = 123,456.7 -> 123,456)
#guard HnGlobal.Capital.taxOf { kind := .realEstate, proceeds := 2345678, cost := 1111111, costs := 0 } == 123456

-- provenance: statute (Ley ISV, Decreto 59-2022, sha256 402e1e7941aa8bfd: «la tasa será del diez y ocho por ciento (18%)»: 1,234,567 x 18/118 = 188,323.3 -> 188,323)
#guard HnGlobal.Consumption.vat.embedded { good := .beer, amount := 1234567 } == 188323

-- provenance: statute (LISR art. 25: «Impuesto del Diez Por Ciento (10%)» on dividends: 1,234,567 x 10 % = 123,456.7 -> 123,456)
#guard (HnGlobal.MF.charges HnGlobal.model [] (gl "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"dividends\":1234567}}")).map (·.due) == [123456]

-- provenance: statute (Decreto 48-2024 sha256 103f9ebb98456897, art. 2 techo «L. 11,903.13» x 12 = 142,837; EM employer 5 %: 142,837 x 5 % = 7,141.85 -> 7,141; IVM 3.5 %: 4,999.295 -> 4,999)
#guard HnGlobal.Social.em.amount 2000000 == 7141 ∧ HnGlobal.Social.ivm.amount 2000000 == 4999

-- provenance: statute (Decreto 48-2024 art. 1 «dos puntos cinco por ciento (2.5%) para el trabajador», art. 2 «L. 11,903.13»; Decreto 47-2024 art. 16 RAP 1.5 % above techo: wage 150,012 -> 1,250,100 c/month; IHSS 5 % x 1,190,313 x 12 = 714,187.8 -> 714,188 c; RAP 1.5 % x 59,787 x 12 = 10,761.66 -> 10,762 c; total 724,950 c -> 7,250 (halfUp 7,249.50); IVM 2.5 % x 140,000 = 3,500)
#guard HnTax.employeeContribution2025 true true 150012 == 7250 ∧ HnTax.employeePension2025 true 140000 == 3500

-- provenance: statute (LISR art. 13 a) and Decreto 59-2020 art. 1 deduction 80,000 over 65, adult medical 30,000 (Decreto 199-2006 art. 30); SAR-01-2026 sha256 d33dd8fa0bdf0fd8 scale: base 400,000 - 80,000 - 30,000 = 290,000; 15 % x (290,000 - 228,324.32) = 9,251.35 -> 9,251; 2025 scale (LISR l.690 «L 217,493.16»): 15 % x 72,506.84 = 10,876.03 -> 10,876)
#guard (HnGlobal.Y2026.person26 400000 0 0 65).tax == 9251 ∧ (HnTax.person 400000 0 0 65).tax == 10876

-- provenance: statute (LISR art. 13 a) «CUARENTA MIL LEMPIRAS (L.40,000.00)»; medical 30,000 from age 60: age 60 base 230,004, 15 % x 12,510.84 = 1,876.63 -> 1,877; age 59 base 260,004, 15 % x 42,510.84 = 6,376.63 -> 6,377)
#guard (HnTax.person 300004 0 0 60).tax == 1877 ∧ (HnTax.person 300004 0 0 59).tax == 6377

-- provenance: statute (LISR 2025 table «L 217,493.16 / L331,638.50 / L771,252.38»: base 371,657 - 40,000 = 331,657; 15 % x 114,145.34 = 17,121.80 + 20 % x 18.50 = 3.70 -> 17,125.50 -> 17,126; ticks bp x centavos: 1500 x 11,414,534 + 2000 x 1 = 17,121,803,000; 17,121,801,000 + 2000 x 43,961,388 + 2500 x 1 = 105,044,579,500)
#guard (HnTax.person 371657 0 0 40).tax == 17126 ∧ HnTax.tabla2025.ticks 33163851 == 17121803000 ∧ HnTax.tabla2025.ticks 77125239 == 105044579500

-- provenance: statute (Decreto 59-2020 sha256 59b7a58262433a2b: «mayores de sesenta y cinco (65) años, con una renta bruta hasta de TRESCIENTOS CINCUENTA MIL LEMPIRAS» exempt: wage 350,000 age 65, IVM 12 x 11,903.13 x 2.5 % = 3,570.94 -> 3,571; base 350,000 - 110,000 - 3,571 = 236,429; 15 % x 8,104.68 = 1,215.70 -> 1,216 saved; 350,001 above the limit -> 0)
#guard HnGlobal.Owner2026.olderTaxSaving "2026" { id := "t", year := 2026, adults := [{ age := 65, wages := 350000 }] } == 1216 ∧ HnGlobal.Owner2026.olderTaxSaving "2026" { id := "t", year := 2026, adults := [{ age := 65, wages := 350001 }] } == 0

-- provenance: statute (Ley de Municipalidades art. 76, md sha256 ee8e0958b4d0ee2b: «tarifa de hasta L.3.50 por millar ... urbanos»; AMDC Plan de Arbitrios art. 11 L.3.50: 2,345,678 x 3.5 / 1000 = 8,209.87 -> 8,209)
#guard (HnGlobal.Y2026.bienesInmuebles26.run [] (gl "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"realEstate\",\"value\":2345678}]}") []).map (·.due) == [8209]

-- provenance: statute (LISR art. 25: dividends «excluidos del gravamen del artículo 22», 2026 key: full 5,200,000 excluded)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":130000000,\"profit\":26000000,\"employees\":50,\"payroll\":26000000,\"dividendsReceived\":5200000,\"participationBp\":2500,\"participationHeldDays\":800,\"participationCost\":780000000}}" with | .ok j => (match parseGlobal j with | .ok g => (HnGlobal.CxeConcepts.deltas HnGlobal.CxeConcepts.params26 g).1 == 5200000 | .error _ => false) | .error _ => false)

end HnGlobal.PinsO8b
