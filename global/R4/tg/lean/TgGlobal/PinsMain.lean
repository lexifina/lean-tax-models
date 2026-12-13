import TgGlobal.Main

/-! # TgGlobal: exact-value pins for the patente sector columns (TgGlobal/Main.lean) and the fuel excise base (O9B).
Law text: `law/tg_cgi_lpf_2025_otr_20261127.pdf` (OTR, CGI et LPF 2025, sha256 7d0df3af53833e47266f...), art. 254 table;
LF 2026 (loi 2025-002) does not amend art. 254 (Y2026/Model.lean notes). Expected values from the law and hand arithmetic. -/

namespace TgGlobal.PinsMain
open TaxKernel TaxKernel.Global Lean

/-- A 2026 company with one business sector and the given turnover. Test helper, no law figure. -/
def patS (s : String) (t : Int) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { turnover := t, profit := 0, payroll := 0 },
    raw := (Json.parse s!"\{\"company\": \{\"sector\": \"{s}\", \"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Json.null }

/-- Patente due under the 2026 model as the executable wires it. Test helper, no law figure. -/
def patDue (s : String) (t : Int) : List Int :=
  match (TgGlobal.withPatenteSectors TgGlobal.dated).forYear 2026 with
  | none => []
  | some m => (m.families.filter (·.isFamily TgGlobal.patente)).flatMap (fun f => (f.run [] (patS s t) []).map (·.due))

-- provenance: statute (CGI art. 254 column "SE/ASS/BE/BTP": "0,75%", "0,80%", "1,00%", "1,20%", rate of the bracket on the whole turnover: 123,456,789 x 0.75 % = 925,925.9 -> 925,925; 7,654,321,987 x 0.80 % = 61,234,575.9 -> 61,234,575; 23,456,789,012 x 1.00 % = 234,567,890.1 -> 234,567,890; 65,432,109,876 x 1.20 % = 785,185,318.5 -> 785,185,318)
#guard [123456789, 7654321987, 23456789012, 65432109876].map (patDue "bank") == [[925925], [61234575], [234567890], [785185318]]
-- provenance: statute (CGI art. 254 column "TEL/TI": "0,80%", "0,95%", "1,00%", "1,20%": 123,456,789 x 0.80 % = 987,654.3 -> 987,654; 7,654,321,987 x 0.95 % = 72,716,058.9 -> 72,716,058; 23,456,789,012 x 1.00 % = 234,567,890; 65,432,109,876 x 1.20 % = 785,185,318)
#guard [123456789, 7654321987, 23456789012, 65432109876].map (patDue "telecom") == [[987654], [72716058], [234567890], [785185318]]
-- provenance: statute (CGI art. 254 column "IND": "0,70%", "0,80%", "0,90%", "1,00%": 123,456,789 x 0.70 % = 864,197.5 -> 864,197; 7,654,321,987 x 0.80 % = 61,234,575; 23,456,789,012 x 0.90 % = 211,111,101.1 -> 211,111,101; 65,432,109,876 x 1.00 % = 654,321,098.8 -> 654,321,098)
#guard [123456789, 7654321987, 23456789012, 65432109876].map (patDue "manufacturing") == [[864197], [61234575], [211111101], [654321098]]
-- provenance: statute (CGI art. 254 brackets "0 500 000 000", "500 000 001 10 000 000 000", "10 000 000 001 50 000 000 000", "> 50 000 000 000", IND column: 500,000,001 x 0.80 % = 4,000,000.008 -> 4,000,000; 10,000,000,001 x 0.90 % = 90,000,000.009 -> 90,000,000; 50,000,000,001 x 1.00 % = 500,000,000.01 -> 500,000,000)
#guard [500000001, 10000000001, 50000000001].map (patDue "manufacturing") == [[4000000], [90000000], [500000000]]

-- provenance: statute (CGI art. 241 "57,76 FCFA" / "48,06 FCFA" par litre included in the price, art. 195 TVA 18 % stripped first: 9,876,543 x 10,000 / 11,800 = 8,369,951.7 -> 8,369,951; petrol 8,369,951 - 442,113 = 7,927,838; diesel 8,369,951 - 367,866 = 8,002,085)
#guard (R4.exciseCharges TgGlobal.accises [{ good := .petrol, amount := 9876543, quantity := 7654321 }, { good := .diesel, amount := 9876543, quantity := 7654321 }]).map (·.relieved) == [7927838, 8002085]

end TgGlobal.PinsMain
