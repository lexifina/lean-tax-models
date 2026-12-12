import TtGlobal.Capital

/-!
# Trinidad and Tobago 2026: capital income and gains of households (1100)

Finance Act 2026 (Act 16 of 2026) s. 21(d) inserts ITA s. 48O, crediting the landlord business surcharge
(Miscellaneous Taxes Act Part XVII, Finance Act 2025 s. 18, in force 1.1.2026) paid for a year of income against
that year's income tax. The surcharge and credit are not computed. The 2026 PIT, like the 2025 PIT, does not
compute income tax on household interest, dividends, rents or gains.
-/

namespace TtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def capF26 : Family := TtGlobal.Capital.capF

def lbsCreditNote : String :=
  "ITA s. 48O (Finance Act 2026 s. 21(d)): the landlord business surcharge paid for the year (Miscellaneous Taxes Act Part XVII: 2.5 % of gross quarterly rent up to $20 000, 3.5 % above) is credited against the year's income tax; the surcharge is not modelled, so the credit is not applied"

/-- 2026 texts for households: unsupported capital income and the s. 48O credit where rent is present. -/
def capNotes26 (g : CanonGlobal) : List String :=
  TtGlobal.Capital.unsupported [] g ++
  (if g.entity != .company && (g.household.rentalIncome != 0 || g.incomes.any (·.kind == .rent)) then [lbsCreditNote] else [])

def gJ (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
def gK (k : String) (w : Nat) : CanonGlobal :=
  gJ ("{\"id\":\"g\",\"household\":{\"id\":\"g\",\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]},\"incomes\":[{\"kind\":\"" ++ k ++ "\",\"amount\":100000}]}")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capF26.name == TtGlobal.Capital.capF.name
#guard ["rent", "interest", "dividend"].all fun k =>
  (capF26.run [] (gK k 1140000) []).isEmpty
#guard (capNotes26 (gK "rent" 200000)).contains lbsCreditNote
#guard !(capNotes26 (gK "interest" 200000)).contains lbsCreditNote

end TtGlobal.Y2026
