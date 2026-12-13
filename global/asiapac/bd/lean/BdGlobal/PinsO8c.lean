import BdGlobal.Y2026.Model
import BdGlobal.Customs

/-! # BD pins (O8C, 13 Dec 2026): exact-value tests of the 2026 VAT business path
(`BdGlobal.Consumption.carriedCharges2026`, the function Y2026/Model calls). Expected values from the
VAT and SD Act 2012 consolidated Bengali text held in ../law/bd_vatsd2012_bdlaws_act1106_20261212.txt
(http://bdlaws.minlaw.gov.bd/act-details-1106.html, read 2026-12-12, sha256 f6b01866...), and arithmetic.
Third Schedule reduced rates and Second Schedule SD rates are carried from 2025 and are not pinned here. -/

namespace BdGlobal.PinsO8c
open TaxKernel TaxKernel.Global

def co (regime : String) (prior projected base sales inputs : Int) : CanonGlobal :=
  BdGlobal.Customs.custT ("{\"id\":\"b\",\"year\":2026,\"date\":\"2026-03-15\",\"entity\":\"company\",\"company\":{\"vatRegime\":\"" ++ regime ++
    "\",\"vatPrevious12MonthsTurnover\":" ++ toString prior ++ ",\"vatNext12MonthsTurnover\":" ++ toString projected ++
    ",\"vatTurnoverTaxBase\":" ++ toString base ++ ",\"sales\":[{\"good\":\"other\",\"net\":" ++ toString sales ++
    "}],\"inputs\":[{\"good\":\"other\",\"net\":" ++ toString inputs ++ "}]}}")

def dues (g : CanonGlobal) : List Int := (BdGlobal.Consumption.carriedCharges2026 (BdGlobal.Y2026.carryInput g)).map (·.due)

-- provenance: statute (VAT and SD Act 2012 s15(3), act1106_20261212.txt f6b01866: «মূসক হার হইবে ১৫ শতাংশ»; registered, sales 1 234 567, inputs 234 567: output 1 234 567 x 15 % = 185 185,05 -> 185 185; input 234 567 x 15 % = 35 185,05 -> 35 185; due 150 000)
#guard dues (co "registered" 0 0 0 1234567 234567) == [150000]
-- provenance: statute (s63(1), same file: «টার্নওভারের উপর ৪ (চার) শতাংশ হারে টার্নওভার কর»; base 3 456 789 x 4 % = 138 271,56 -> 138 271; VAT line 0)
#guard dues (co "turnover" 4000000 4500000 3456789 3456789 0) == [0, 138271]
-- provenance: statute (s2(57), same file: «নিবন্ধনসীমা ... ৫০ (পঞ্চাশ) লক্ষ টাকার সীমা»: prior turnover 5 000 000 is within the turnover regime, 5 000 001 is not (no charge))
#guard dues (co "turnover" 5000000 5000000 1000000 1000000 0) == [0, 40000] ∧ dues (co "turnover" 5000001 5000000 1000000 1000000 0) == []
-- provenance: statute (s2(48), same file: «তালিকাভুক্তিসীমা ... ৩০ (ত্রিশ) লক্ষ»: below-threshold person at prior 3 000 000 qualifies (VAT 0), at 3 000 001 does not; a turnover person needs prior above 3 000 000)
#guard dues (co "belowThreshold" 3000000 3000000 0 3000000 0) == [0] ∧ dues (co "belowThreshold" 3000001 3000000 0 3000000 0) == [] ∧
  dues (co "turnover" 3000000 3000000 1000000 1000000 0) == []

end BdGlobal.PinsO8c
