import GrGlobal.Y2026.Pit.Country
/-! Exact-value pins (agent O8C, ltm-o8c) for literal sites of `GrGlobal/Y2026/Pit/Calc.lean` (donations, art.19(1)),
`GrGlobal/Y2026/Pit/Country.lean` (art.28Γ presumed minimum trienniums; ν.4387/2016 art.20(2) age 62).
Texts: ΚΦΕ (ν.4172/2013) codification ΑΔΑ Ε7ΔΠΗ-Φ32 of 6.4.2026 (held jobs/owngr/gr_kfe_codif_20260406_check.pdf,
sha 167f10cf): art.19(1) «μειώνεται κατά είκοσι τοις εκατό (20%) ... υπερβαίνουν ... εκατό (100) ευρώ ... πέντε τοις
εκατό (5%) του φορολογητέου εισοδήματος»; art.28Γ(1)/28Α(2)(α) «προσαυξάνεται κατά δέκα τοις εκατό (10%)» per triennium;
ν.4387/2016 art.20(2) (law/n4387_2016_text-layer_greece-law.txt line 1311) «δεν έχουν συμπληρώσει το εξηκοστό δεύτερο
(62ο) έτος». Year in force: 2026. Expected values by hand. -/
namespace GRTax26.PinsO8cPit
open GRTax26 Lean

-- provenance: statute (ΚΦΕ art.19(1) «υπερβαίνουν ... εκατό (100) ευρώ»: donations 10000 cents = 100 € do not exceed 100 €, no reduction; base tax 705308 cents for self-employment 3456789)
#guard (personCalc 2026 { selfEmp := 3456789, donations := 10000 }).mainTax == 705308
-- provenance: statute (ΚΦΕ art.19(1) «είκοσι τοις εκατό (20%)»: donations 10001 cents; 20 % = 2000.2 → 2000; 705308 − 2000 = 703308)
#guard (personCalc 2026 { selfEmp := 3456789, donations := 10001 }).mainTax == 703308
-- provenance: statute (ΚΦΕ art.19(1) «πέντε τοις εκατό (5%) του φορολογητέου εισοδήματος»: cap 5 % × 3456789 = 172839.45 → 172839; 20 % = 34567.8 → 34568; 705308 − 34568 = 670740)
#guard (personCalc 2026 { selfEmp := 3456789, donations := 200000 }).mainTax == 670740

def hl (y : Nat) : TaxKernel.HouseholdLine :=
  { id := "g", year := 2026, raw := Json.mkObj [("gr_art28CCountedBusinessYear1", toJson ((y:Nat):Int))] }
-- provenance: statute (ΚΦΕ art.28Γ(1): minimum wage 920 € × 14 = 12880 €, × 1.10 after the 2nd triennium = 14168 € = 1416800 cents for years 7-9)
#guard presumedMinimum (hl 9) 0 == 1416800
-- provenance: statute (ΚΦΕ art.28Γ(1) «δέκα τοις εκατό (10%)»: years 10-12: 1416800 × 1.10 = 1558480)
#guard presumedMinimum (hl 10) 0 == 1558480
#guard presumedMinimum (hl 12) 0 == 1558480
-- provenance: statute (ΚΦΕ art.28Γ(1): years 13+: 1558480 × 1.10 = 1714328)
#guard presumedMinimum (hl 13) 0 == 1714328

-- provenance: statute (ν.4387/2016 art.20(2) «δεν έχουν συμπληρώσει το εξηκοστό δεύτερο (62ο) έτος»: public-sector pensioner aged 61 exempt)
#guard (toPersons { id := "g", year := 2026, adults := [{ age := 61, pension := 12345 }], raw := Json.mkObj [("gr_publicSector1", true)] }).map (·.pensionResourceExempt) == [true]
-- provenance: statute (ν.4387/2016 art.20(2): aged 62, not exempt)
#guard (toPersons { id := "g", year := 2026, adults := [{ age := 62, pension := 12345 }], raw := Json.mkObj [("gr_publicSector1", true)] }).map (·.pensionResourceExempt) == [false]

end GRTax26.PinsO8cPit
