import GrGlobal.HouseholdConcepts
/-! Exact-value pins (agent O8C, ltm-o8c) for literal sites of `GrGlobal/HouseholdConcepts.lean` listed in
`the build tools` (lines 360, 367, 381, 387, 390). Tax year 2026 (`rules26 = rules25`).
Texts: gr/law/kfe_art015_v20251219_greece-law.md (sha8 8c106363, ΚΦΕ ν. 4172/2013 art. 15 par. 3);
gr/law/kfe_art013_v20251219_greece-law.md (sha8 d1498962, art. 13 par. 2); official ΚΦΕ codification 06.04.2026,
ADA Ε7ΔΠΗ-Φ32 (held jobs/owngr/gr_kfe_codif_20260406_check.pdf, sha256 167f10cf4bf77f29…), art. 14 par. 1 ιβ.
Expected values worked out by hand from the text. -/
namespace GrGlobal.PinsO8cHh
open Lean TaxKernel TaxKernel.Global GrGlobal.HouseholdConcepts

/-- separate tax of the termination-payment rule of the 2026 rule list on an amount `x` (euro) -/
def termTax (x : Int) : Int :=
  match rules26.head? with
  | some r => (match r.acts with | [.scale _ bands m] => bp (bandTax bands x) m | _ => -1)
  | none => -1

def car (p age : Int) (co2 : Option Int := none) : Int :=
  grCarCents (Json.mkObj ([("companyCarListPrice", toJson p), ("companyCarAgeYears", toJson age)] ++
    (match co2 with | some c => [("carCo2", toJson c)] | none => [])))

-- provenance: statute (kfe_art015 8c106363 art. 15 par. 3 «<60.000 0% 60.000,01- 100.000 10% 100.000,01- 150.000 20% >150.000 30%»: 70000 → 10000 × 10 % = 1000)
#guard termTax 70000 == 1000
-- provenance: statute (kfe_art015 8c106363 art. 15 par. 3 «60.000,01- 100.000 10% 100.000,01- 150.000 20%»: 123450 → 40000 × 10 % + 23450 × 20 % = 4000 + 4690 = 8690)
#guard termTax 123450 == 8690
-- provenance: statute (kfe_art015 8c106363 art. 15 par. 3 «>150.000 30%»: 187650 → 4000 + 50000 × 20 % + 37650 × 30 % = 4000 + 10000 + 11295 = 25295)
#guard termTax 187650 == 25295
-- provenance: statute (kfe_art015 8c106363 art. 15 par. 3 «<60.000 0%»: 59990 → 0)
#guard termTax 59990 == 0

-- provenance: statute (kfe_art013 d1498962 art. 13 par. 2 α-στ «4% … 14.000 … 20% … 17.000 … 33% … 20.000 … 35% … 25.000 … 37% … 30.000 … 20%», «i) 0-2 έτη καμία μείωση»: ΛΤΠΦ 66405, age 2 → 560 + 600 + 990 + 1750 + 1850 + 36405 × 20 % (7281) = 13031.00 € = 1303100 cents)
#guard car 66405 2 == 1303100
-- provenance: statute (kfe_art013 d1498962 art. 13 par. 2 «ii) 3-5 έτη μείωση δέκα τοις εκατό (10%)»: 13031 × 90 % = 11727.90 € = 1172790 cents, ages 3 and 5)
#guard car 66405 3 == 1172790 && car 66405 5 == 1172790
-- provenance: statute (kfe_art013 d1498962 art. 13 par. 2 «iii) 6-9 έτη μείωση είκοσι πέντε τοις εκατό (25%)»: 13031 × 75 % = 9773.25 € = 977325 cents, ages 6 and 9)
#guard car 66405 6 == 977325 && car 66405 9 == 977325
-- provenance: statute (kfe_art013 d1498962 art. 13 par. 2 «iv) Από 10 έτη και μετά μείωση πενήντα τοις εκατό (50%)»: 13031 × 50 % = 6515.50 € = 651550 cents)
#guard car 66405 10 == 651550
-- provenance: statute (ΚΦΕ codification ADA Ε7ΔΠΗ-Φ32 art. 14 par. 1 ιβ «οχήματος μηδενικών ή χαμηλών ρύπων έως 50 γρ. CO2/χλμ. και με Λ.Τ.Π.Φ. έως σαράντα χιλιάδες (40.000) ευρώ»: CO2 50, ΛΤΠΦ 40000 → 0)
#guard car 40000 0 (some 50) == 0
-- provenance: statute (art. 14 par. 1 ιβ «έως 50 γρ.» and art. 13 par. 2: CO2 51, ΛΤΠΦ 40000 → 560 + 600 + 990 + 1750 + 1850 + 10000 × 20 % = 7750 € = 775000 cents)
#guard car 40000 0 (some 51) == 775000
-- provenance: statute (art. 14 par. 1 ιβ «έως σαράντα χιλιάδες (40.000) ευρώ» and art. 13 par. 2: CO2 50, ΛΤΠΦ 40001 → 7750 + 0.20 = 7750.20 € = 775020 cents)
#guard car 40001 0 (some 50) == 775020

-- provenance: independent (ΚΦΕ art. 11 par. 4, kfe_art011 sha8 c4cf6615, «το εισόδημα του ανήλικου τέκνου προστίθεται στα εισοδήματα του γονέα»; majority at 18 is Αστικός Κώδικας art. 127, text not held: age 17 added to the parent, age 18 not)
#guard (match rules26 with
  | _ :: _ :: r3 :: r4 :: _ =>
    let c17 := Json.mkObj [("age", toJson (17 : Int)), ("childInvestmentIncome", toJson (12345 : Int))]
    let c18 := Json.mkObj [("age", toJson (18 : Int)), ("childInvestmentIncome", toJson (12345 : Int))]
    r3.taxable c17 Json.null == 12345 && r3.taxable c18 Json.null == 0 &&
    r4.taxable c17 Json.null == 0 && r4.taxable c18 Json.null == 12345
  | _ => false)

end GrGlobal.PinsO8cHh
