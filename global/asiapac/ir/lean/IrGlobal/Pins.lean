import IrGlobal.Y2026.Model
import IrGlobal.Y2026.Vat26
import IrGlobal.Consumption
import IrGlobal.Cover
import IrGlobal.Social
import IrGlobal.Other
import IrTax.Basic

/-!
# IR 2026 exact-value pins (ltm-o7c, step 2)

Exact-value tests at inputs where each literal listed in `probe/ir.survivors.tsv` changes the result.
Expected values are worked out by hand from the cited texts, not from the model's output.
The 1404 Budget Law figures are carried to the 2026 key (the model's year plan says so); no 1405 text was read.
-/

namespace IrGlobal.Pins
open TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- provenance: statute (DTA art. 131 as amended 31.4.1394: 15 % to 500,000,000, 20 % to 1,000,000,000, 25 % above; Budget Law 1404 Note 1(ث) exemption 2,000,000,000, dotic scan; carried to 1405. Excess 1,234,567,891: 75,000,000 + 100,000,000 + 0.25 x 234,567,891 = 58,641,972.75 -> 233,641,972)
#guard IrGlobal.Y2026.businessTax 3234567891 == 233641972
-- provenance: statute (same: 2,000,000,001 leaves 1 rial above the exemption; 0.15 x 1 rounds down to 0)
#guard IrGlobal.Y2026.businessTax 2000000001 == 0
-- provenance: statute (same: excess 600,000,000: 75,000,000 + 0.20 x 100,000,000 = 95,000,000)
#guard IrGlobal.Y2026.businessTax 2600000000 == 95000000

def selfEmp (v : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"s\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"s\",\"adults\":[\{\"age\":45,\"selfEmployment\":{v}}]}}"

-- provenance: statute (Budget Law 1404 Note 1(ث): base after the 2,000,000,000 exemption is 3,234,567,891 - 2,000,000,000 = 1,234,567,891; tax as above 233,641,972)
#guard (IrGlobal.Y2026.businessFamily26.run [] (selfEmp 3234567891) []).map (fun c : Charge => (c.relieved, c.due)) == [(1234567891, 233641972)]

def company (p : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":\{\"profit\":{p}}}"

-- provenance: statute (DTA art. 105: 25 % of the taxable income of legal persons; 0.25 x 123,456,789 = 30,864,197.25 -> 30,864,197)
#guard (IrGlobal.Cover.extra (fun _ _ => Lean.Json.null) [] (company 123456789)).map (fun c : Charge => c.due) == [30864197]

-- provenance: statute (DTA art. 143 mokarrar, MEFA text: 0.5 % of the sale value; 0.005 x 123,456,789 = 617,283.945 -> 617,284 to the nearest rial)
#guard IrGlobal.Other.shareTransferTax { kind := .listedShares, proceeds := 123456789, cost := 0 } == 617284
-- provenance: statute (same: 0.005 x 100 = 0.5, rounded half up to 1)
#guard IrGlobal.Other.shareTransferTax { kind := .listedShares, proceeds := 100, cost := 0 } == 1

-- provenance: statute (Budget Law 1404 Note 1(خ): VAT 10 %, carried to 1405; tax inside a tax-inclusive 12,345: 12,345 x 10/110 = 1,122.27 -> 1,122)
#guard IrGlobal.Y2026.Vat26.vat26.basket [{ good := .other, amount := 12345 }] == 1122
-- provenance: statute (same rate on the 1404 clothing basket: 1,122)
#guard IrGlobal.Consumption.vat1404.basket [{ good := .clothing, amount := 12345 }] == 1122

-- provenance: statute (Budget Law 1404 Note 1(ز)(1)-(2): exempt to 2,880,000,000 then 10 %: 0.10 x 10 = 1; carried to 1405)
#guard IrTax.salaryTax 2880000010 == 1
#guard IrTax.salaryTax 2880000000 == 0
-- provenance: statute (Note 1(ز)(2): 72,000,000 + 144,000,000 + 0.20 x 440,000,111 = 88,000,022.2 -> 304,000,022)
#guard IrTax.salaryTax 5000000111 == 304000022
-- provenance: statute (Note 1(ث): the art. 101 exemption, cited figure; the computation path uses the same 2,000,000,000 in businessTax, pinned above)
#guard IrTax.businessExemption == 2000000000

def wage (w : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"w\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"w\",\"adults\":[\{\"age\":41,\"wages\":{w}}]}}"

-- provenance: statute (Social Security Act 1354 art. 28(1) employer 20 % + Unemployment Insurance Act employer 3 % = 23 %; 0.23 x 1,234,567 = 283,950.41 -> 283,950)
#guard (IrGlobal.Social.fam0.run [] (wage 1234567) []).map (fun c : Charge => c.due) == [283950]

end IrGlobal.Pins
