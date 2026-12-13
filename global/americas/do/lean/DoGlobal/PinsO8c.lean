import DoTax.Basic
import DoGlobal.Social
import DoGlobal.Consumption
import DoGlobal.Residence
import DoGlobal.MF
import DoGlobal.HouseholdConcepts
import DoGlobal.Model
import DoGlobal.Y2026.Model

/-! # DO pins (O8C): exact-value tests of literal sites (expected values from the statute and hand arithmetic).
Unread for 2026 (not pinned from law here): Ley 30-26 (not held) for the 15 % final rent withholding, the cheques
2 per mil, F2Gifts 1,000,000 / 2,000,000 / 416,220, IPI 10,190,833 / 10,695,494 and the art. 296 thresholds (2025 DGII
indexed figures carried into 2026). SRL 1.10 % (TSS FAQ no. 13) is not in a held statute text: pinned to the
existing convention only. -/

namespace DoGlobal.PinsO8c
open Lean TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: statute (CT art. 296, do/law ct_titulo2_wb20250404.txt sha 98a2cb724f59b2e3 l. 990-992: «15%», «20%», «25%»; thresholds 2025 DGII indexed, unread for 2026: 15 % x (500,000 - 416,220) = 12,567)
#guard DoTax.printedTax 500000 == 12567
-- provenance: statute (CT art. 296 «20%»: 31,216 + 20 % x (700,000 - 624,329) = 31,216 + 15,134.2 = 46,350)
#guard DoTax.printedTax 700000 == 46350
-- provenance: statute (CT art. 296 «25%»: 79,776 + 25 % x (1,000,000 - 867,123) = 79,776 + 33,219.25 = 112,995)
#guard DoTax.printedTax 1000000 == 112995

-- provenance: statute (Ley 87-01 art. 15/18, do_ley87-01_actualizada_2020-07_20261127.txt sha 49e0c66809c7b6c5 l. 487 «inferior a cinco (5) salarios mínimos nacional»; TSS Res. 01-2025 sha 5e3dc0586578b187 l. 166 «RD$21,674.80», l. 178 «RD$23,223.00»: limits 60 x 21,674.80 = 1,300,488 (January), 60 x 23,223 = 1,393,380 (Feb-Dec); 1,393,379: January twelfth 116,114 taxable, rest exempt)
#guard DoTax.taxablePension 1393379 none 2026 == 116114
-- provenance: statute (same: at 1,393,380 the limit is reached in every month, all taxable)
#guard DoTax.taxablePension 1393380 none 2026 == 1393380

-- provenance: statute (Ley 87-01 l. 1449 «(2.87%) a cargo del afiliado»; Res. 01-2025 l. 193 «RD$433,496.00 RD$464,460.00»: 287 x (5,201,952 + 11 x 5,573,520) = 19,088,562,864)
#guard DoTax.afpNumerator 12345678 none 2026 == 19088562864
-- provenance: statute (Ley 87-01 l. 2819 «(3.04%) a cargo del afiliado»; Res. 01-2025 l. 191 «RD$216,748.00 RD$232,230.00»: 304 x (2,600,976 + 11 x 2,786,760) / 120,000 = 84,246)
#guard (DoTax.person { wages := 12345678 } none 2026).sfs == 84246
-- provenance: statute (2.87 %: 19,088,562,864 / 120,000 = 159,071)
#guard (DoTax.person { wages := 12345678 } none 2026).afp == 159071
-- provenance: statute (3.04 %, Res. 01-2024 sha 817953f3228d024a l. 200 193,525 Jan-Mar 2025, Res. 01-2025 216,748 Apr-Dec: 304 x (3 x 2,322,300 + 9 x 2,600,976) / 120,000 = 76,951)
#guard (DoTax.person { wages := 12345678 } none 2025).sfs == 76951
-- provenance: statute (Ley 87-01 art. 15 exemption of cotizaciones; CT art. 296 «25%»: social 29,198,185,008 / 120,000 = 243,318; taxable 12,102,360; 79,776 + 25 % x (12,102,360 - 867,123) = 2,888,585)
#guard (DoTax.person { wages := 12345678 } none 2026).tax == 2888585

-- provenance: statute (CT art. 345, ct_titulo3_itbis.txt sha 0e1592e4698d42ab l. 706 «18% para el año 2013»: 1,234,567 x 18 / 118 = 188,323)
#guard DoGlobal.Consumption.vat.embedded { good := .clothing, amount := 1234567 } == 188323
-- provenance: statute (CT art. 381, ct_titulo4_isc sha 8e4f4406fc4f80ff l. 507 «Artículo 381. Servicio De Telecomunicaciones: Tasa 10%»: 1,234,567 / (1.18 x 1.10) = 951,130; 10 % = 95,113)
#guard DoGlobal.Consumption.svcIsc 1234567 1000 1800 == (951130, 95113)
-- provenance: statute (CT art. 383 «dieciseis por ciento (16%)»: 1,234,567 / 1.16 = 1,064,281; 16 % = 170,284)
#guard DoGlobal.Consumption.svcIsc 1234567 1600 0 == (1064281, 170284)
-- provenance: statute (arts. 381, 383, 344: telecom 10 % with ITBIS 18 % on top; insurance 16 %, ITBIS-exempt)
#guard DoGlobal.Consumption.svcLines.map (fun l => (l.2.2.1, l.2.2.2.1)) == [(1000, 1800), (1600, 0)]

-- provenance: statute (Ley 87-01 l. 2820 «(7.09%) del empleador»: 7.09 % x 1,234,567 = 87,530)
#guard DoGlobal.Social.sfs.amount 1234567 == 87530
-- provenance: statute (Ley 87-01 l. 1450 «(7.10%) a cargo del empleador»: 7.10 % x 1,234,567 = 87,654)
#guard DoGlobal.Social.svds.amount 1234567 == 87654
-- provenance: independent (SRL 1.10 %, TSS FAQ no. 13, statute text unread: capped at 1,012,522 -> 1.10 % = 11,137)
#guard DoGlobal.Social.srl.amount 1234567 == 11137
-- provenance: statute (Ley 116-80 art. 24 a), ley116-80 sha 08ebeb930c32c4f1 l. 402 «El uno por ciento (1%)»: 12,345)
#guard DoGlobal.Social.infotep.amount 1234567 == 12345
-- provenance: statute (Ley 87-01 art. 143 ten minimum salaries; Res. 01-2024 l. 200 193,525 x 3 months + Res. 01-2025 216,748 x 9 months)
theorem topeSfs_anchor : DoGlobal.Social.topeSfs = 3*193525 + 9*216748 := by decide
-- provenance: statute (Ley 87-01 art. 57 twenty minimum salaries; Res. 01-2024 l. 198 387,050 x 3 + Res. 01-2025 433,496 x 9)
theorem topeSvds_anchor : DoGlobal.Social.topeSvds = 3*387050 + 9*433496 := by decide
-- provenance: statute (CNSS Res. 151-10 four minimum salaries; Res. 01-2024 l. 202 77,410.00 x 3 + Res. 01-2025 86,699.20 x 9, cents dropped)
theorem topeSrl_anchor : DoGlobal.Social.topeSrl = (3*7741000 + 9*8669920)/100 := by decide

-- provenance: statute (CT art. 297 Párr. II l. 1025 «A partir del ejercicio fiscal 2015: 27%»; arts. 306/308 l. 1234/1282 «el diez por ciento (10%)»: 27 % x 1,234,567 = 333,333; 10 % = 123,456)
#guard (DoGlobal.Residence.nrCharges (gl "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40,\"resident\":false,\"wages\":1234567}],\"interest\":1234567,\"dividends\":1234567}}")).map (·.due) == [333333, 123456, 123456]
-- provenance: statute (CT art. 306 bis «diez por ciento (10%)»: 10 % x 1,234,567 = 123,456)
#guard (DoGlobal.MF.charges DoGlobal.model [] (gl "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"interest\":1234567}}")).map (·.due) == [123456]
-- provenance: statute (CT art. 308 l. 1282 «el diez por ciento (10%)»: 123,456)
#guard (DoGlobal.MF.charges DoGlobal.model [] (gl "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"dividends\":1234567}}")).map (·.due) == [123456]
-- provenance: statute (CT arts. 318, 297 Párr. I 27 % on housing; art. 308 10 % on dividends and liquidation surplus)
#guard (match DoGlobal.HouseholdConcepts.rules25 with
  | [_, _, r3, _, r5, _, r7] =>
    (match r3.acts, r5.acts, r7.acts with
     | [.levy _ _ _ _ 2700], [.flat _ 1000], [.flat _ 1000] => true
     | _, _, _ => false)
  | _ => false)

end DoGlobal.PinsO8c
