import RwGlobal.Model
import RwGlobal.Capital
/-! O5D pins for probe survivors (13 Dec 2026). Expected values worked by hand from the law. -/
namespace RwGlobal.PinsO5D
open Lean TaxKernel

-- provenance: statute (Law 003/2016 art. 7: employee maternity 0.3 % of gross salary; floor(0.003 * 3,456,789) = floor(10,370.367) = 10,370)
#guard (RwTax.out { id := "r", year := 2026, adults := [{ wages := 3456789 }] }).detail.lookup "maternityEmployee" == some (Lean.toJson (10370 : Int))
-- provenance: statute (P.O. 086/01 art. 1 + Law 05/2015 art. 8: employee pension 6 %; floor(0.06 * 3,456,789) = floor(207,407.34) = 207,407)
#guard (RwTax.out { id := "r", year := 2026, adults := [{ wages := 3456789 }] }).detail.lookup "pensionEmployee" == some (Lean.toJson (207407 : Int))
-- provenance: statute (Law 027/2022 art. 51: dividend withholding 15 % = 1500 bp when no listing fact is given)
#guard RwGlobal.dividendFactsRate (Json.mkObj []) == some 1500
-- provenance: statute (Law 027/2022 art. 51: 15 % for an unlisted resident payer)
#guard RwGlobal.dividendFactsRate (Json.mkObj [("payerResidentRwanda", Json.bool true), ("listedOnCapitalMarket", Json.bool false)]) == some 1500

end RwGlobal.PinsO5D
