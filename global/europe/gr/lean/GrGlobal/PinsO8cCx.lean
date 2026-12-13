import GrGlobal.Consumption
/-! Exact-value pins (agent O8C, ltm-o8c) for literal sites of `GrGlobal/Consumption.lean` listed in
`the build tools` (lines 33, 48, 69, 70, 81). Expected values by hand.
Texts: ν.5222/2025 Εθνικός Τελωνειακός Κώδικας (exchange/law/GR/gr_law5222_2025_coverage.pdf, sha8 eb5b2f85)
«ογδόντα δύο ευρώ και πενήντα λεπτά (82,50) ανά χίλια (1.000) τεμάχια», «26%», «εκατόν δεκαεπτά ευρώ και πενήντα
λεπτών (117,50) ανά χίλια (1.000) τεμάχια τσιγάρων», «δύο χιλιάδες τετρακόσια πενήντα (2.450) ευρώ, ανά εκατόλιτρο
άνυδρης αιθυλικής αλκοόλης»; Κώδικας ΦΠΑ ν.5144/2024 (exchange/law/GR/gr_law5144_2024_official.pdf, sha8 5da7eb8b)
άρθρο 36 παρ. 2 «στρογγυλοποιείται στην αμέσως μεγαλύτερη ακέραια μονάδα». Year in force: 2026 (same rates on the
2025 key, which uses the `*2025` functions). Quantities are thousandths of a stick / litre. -/
namespace GrGlobal.PinsO8cCx
open Lean TaxKernel TaxKernel.Global
open GrGlobal.Consumption

def cig (q a : Int) : Spend := { good := .cigarettes, amount := a, quantity := q }
def g25 (s : Spend) : CanonGlobal := { (default : CanonGlobal) with year := 2025, consumption := [s] }

-- provenance: statute (ν.5222/2025 eb5b2f85 «82,50 ανά χίλια», «26%», «117,50»: 12345.678 sticks, price 54321; specific 12345678 × 33 / 400000 = 1018.5 → 1018; ad valorem 54321 × 26 % = 14123.46 → 14123; minimum 12345678 × 47 / 400000 = 1450.6 → 1450; duty max(15141, 1450) = 15141)
#guard (excise.charges [cig 12345678 54321]).map (·.due) == [15141]
-- provenance: statute (ν.5222/2025 eb5b2f85 «117,50 ανά χίλια (1.000) τεμάχια τσιγάρων»: 23456.789 sticks, price 1003; specific 1935.18 → 1935, ad valorem 260.78 → 260, sum 2195; minimum 23456789 × 47 / 400000 = 2756.17 → 2756)
#guard (excise.charges [cig 23456789 1003]).map (·.due) == [2756]
-- provenance: statute (ν.5222/2025 eb5b2f85 «82,50», «26%»: 2025 key, 12345.940 sticks, price 54321; (12345940 × 825 + 54321 × 2600000) / 10^7 = 151420000500 / 10^7 = 15142.00005 → 15142 > minimum 1450)
#guard (cigaretteCharges2025 (g25 (cig 12345940 54321))).map (·.due) == [15142]
-- provenance: statute (ν.5222/2025 eb5b2f85 «26%»: 2025 key, 2352.608 sticks, price 98765; (2352608 × 825 + 98765 × 2600000) / 10^7 = 258729901600 / 10^7 = 25872.99 → 25872 > minimum 276)
#guard (cigaretteCharges2025 (g25 (cig 2352608 98765))).map (·.due) == [25872]
-- provenance: statute (ν.5222/2025 eb5b2f85 «117,50»: 2025 key, 23480.852 sticks, price 1003; minimum 23480852 × 1175 / 10^7 = 2759.0001 → 2759 > ordinary 2197)
#guard (cigaretteCharges2025 (g25 (cig 23480852 1003))).map (·.due) == [2759]
-- provenance: statute (ν.5222/2025 eb5b2f85 «2.450 ευρώ, ανά εκατόλιτρο άνυδρης»: 2025 key, 6592.121 l at 37.36 % vol; 6592121 × 3736 × 49 / 20000000 = 1206780038744 / 2·10^7 = 60339.0019 → 60339 (24.50 €/l pure alcohol))
#guard (spiritCharges2025 (g25 { good := .spirits, amount := 0, quantity := 6592121, abvBp := 3736 })).map (·.due) == [60339]
-- provenance: statute (ν.5144/2024 5da7eb8b art. 36(2) «στρογγυλοποιείται στην αμέσως μεγαλύτερη ακέραια μονάδα»: taxable sales 1000 of 3000 (other 2000 financial, exempt) → 33.33 % → 34 % = 3400 bp)
#guard vat.proRataLawBp [{ good := .other, net := 1000 }, { good := .financial, net := 2000 }] == 3400

end GrGlobal.PinsO8cCx
