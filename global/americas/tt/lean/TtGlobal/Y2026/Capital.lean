import TtGlobal.Capital
import TtGlobal.Y2026.PitLine

/-!
# Trinidad and Tobago 2026: capital income and gains of households (1100), stacked on the 2026 PIT

(changed): Finance Act 2025 (Act 14 of 2025) and Finance Act 2026 (Act 16 of 2026) read for every
amended Act: the ITA rates and allowance (ss. 18, 40: 25 % to $1 000 000, 30 % above; $90 000) are not amended; FA 2026
s. 21(d) inserts ITA s. 48O, crediting the landlord business surcharge (Miscellaneous Taxes Act Part XVII, FA 2025
s. 18, in force 1.1.2026) paid for a year of income against that year's income tax. The surcharge is not modelled (no
quarterly rent input; summary entry 18), so the credit is not applied and is listed. The 2025 family stacks on the 1.x
PIT; this one stacks the same items on the 2026 PIT copy (`TtTax26`, NIS 16.2 % from 5.1.2026, 70 % deductible), as
PATTERN requires for a family that captured the PIT. The 1.x taxes none of these items (its own note: 'interest,
dividends (withholding, Third Schedule Part II), rents and gains not modelled'), so the stacked charge is 0 in both
years, as in 2025.
-/

namespace TtGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon Lean

/-- The 2026 PIT copy's income tax of a household: for stacking (`stackedTax`). -/
def pitOf26 (args : List String) (c : Canon) : Int := jsonIncomeTax ((TtTax26.country.computeWith args c).toJson)

def capF26 : Family :=
  stackFamily pitOf26 ("1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)" ++
    "; 2026: stacked on the 2026 PIT copy (NIS 16.2 % from 5.1.2026); ITA ss. 18, 40 not amended by Finance Act 2025 or 2026; ITA s. 48O credit of the landlord business surcharge not applied (the surcharge is not modelled)")

def lbsCreditNote : String :=
  "ITA s. 48O (Finance Act 2026 s. 21(d)): the landlord business surcharge paid for the year (Miscellaneous Taxes Act Part XVII: 2.5 % of gross quarterly rent up to $20 000, 3.5 % above) is credited against the year's income tax; the surcharge is not modelled, so the credit is not applied"

/-- 2026 texts for households: the 2025 stacking notes and the s. 48O credit where rent is present. -/
def capNotes26 (g : CanonGlobal) : List String :=
  TtGlobal.Capital.unsupported [] g ++
  (if g.entity != .company && (g.household.rentalIncome != 0 || g.incomes.any (·.kind == .rent)) then [lbsCreditNote] else [])

def gJ (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
def gK (k : String) (w : Nat) : CanonGlobal :=
  gJ ("{\"id\":\"g\",\"household\":{\"id\":\"g\",\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]},\"incomes\":[{\"kind\":\"" ++ k ++ "\",\"amount\":100000}]}")
def hR (w : Nat) : Json :=
  P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"rentalIncome\":100000,\"children\":[]}")

#guard capF26.name == TtGlobal.Capital.capF.name
-- the family charges the 2026 PIT line's income tax with the rent less without it
#guard (capF26.run [] (gK "rent" 1140000) []).map (·.due) == [jsonIncomeTax (pitLine26 [] (hR 1140000)) - jsonIncomeTax (pitLine26 [] (hh 1140000))]
-- the 1.x computes no tax on interest, dividends, rents or gains (its note: 'not modelled'): the stacked charge is
-- 0 in both years for every kind
#guard ["rent", "interest", "dividend"].all fun k =>
  (capF26.run [] (gK k 1140000) []).map (·.due) == [0] && (TtGlobal.Capital.capF.run [] (gK k 1140000) []).map (·.due) == [0]
#guard (capNotes26 (gK "rent" 200000)).contains lbsCreditNote
#guard !(capNotes26 (gK "interest" 200000)).contains lbsCreditNote

end TtGlobal.Y2026
