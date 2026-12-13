import AmGlobal.Capital
import AmGlobal.Y2026.Pit

/-! # Armenia 2026: capital income and gains routed through the 2026 PIT (builder B1)

The 2025 family routes a line's disposals and extra incomes into the 1.x PIT (`R5Common.stackedCapital` on
`AmTax.country`): a stacked family, so it is rebuilt on the 2026 PIT (`Y2026.Pit.k26`, PATTERN § 2), not reused.
Tax Code art. 150 parts 1-9 (the rates the 1.x model applies: interest, dividends, rent, property sale 10 %) are
identical in armenia-law HEAD 7a25e132 and the 2025-07-01 version 2005a83b; art. 147 changes only wording, an
expropriation item and crypto rules (research am 0, reviewer M3, A). Grade B as in 2025: the routing rule is not read
from the code. -/

namespace AmGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global R5Common Lean

def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (AmGlobal.Y2026.Pit.k26.computeWith args c).toJson

def capital26 : Family :=
  stackedCapital pitOf26 "Income tax on capital income and gains (routed)"
    "Tax Code art. 147, 150 as applied by the 1.x model (property-sale, interest, dividend and rent rates); 2026: art. 150 parts 1-9 identical in armenia-law HEAD 7a25e132 (research am 0, A); priced on the 2026 PIT"

def families : List Family := [capital26]

def gLine (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with
    | .ok g => g
    | .error _ => default
  | .error _ => default

-- results/cases.jsonl am-h2: real-estate gain 10 000 000 and dividends 1 000 000 on wages 3 600 000
def h2 : CanonGlobal := gLine "{\"id\":\"am-h2\",\"schema\":\"global/2.0\",\"household\":{\"adults\":[{\"age\":40,\"wages\":3600000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":40000000,\"cost\":30000000,\"heldMonths\":24}],\"incomes\":[{\"kind\":\"dividend\",\"amount\":1000000}]}"
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

-- 10 % of the 10 000 000 gain + 5 % of the 1 000 000 dividends = 1 050 000, in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues capital26 h2 == [1050000]
#guard dues AmGlobal.capital h2 == [1050000]
-- wages only: nothing routed, no charge
#guard dues capital26 (gLine "{\"id\":\"w\",\"schema\":\"global/2.0\",\"household\":{\"adults\":[{\"age\":40,\"wages\":3600000}]}}") == []

end AmGlobal.Y2026.Capital
