import CnhkGlobal.Property

/-!
# Hong Kong, China 2026: ad valorem stamp duty (4400; builder 6, errata reviewer M cn-hk 7, grade A)

Stamp Duty (Amendment) Ordinance 2026 (No. 3 of 2026) s. 14, SDO Cap. 117 Sch. 1 head 1 (1)/(1A) Scale 2 (l), (m) (HKLII
version 2026-02-26): for instruments executed on or after 26 February 2026, residential property: 4.25 % up to $100,000,000,
$4,250,000 + 30 % of the excess over $100,000,000 up to $109,574,470, 6.5 % above; the bands up to $21,739,120 unchanged.
Non-residential property moves to a new Scale 3 with the bands of the former Scale 2 (top 4.25 %). Model: a `home` purchase is
residential; a `realEstate` or `land` purchase above $100,000,000 executed from 26.2.2026 is not booked (residential or not
unknown: listed, grade C); an undated purchase is booked only where both scales agree. s. 79 transitional additional duty
(26.2.2026 to gazettal) not modelled.
Historical execution dates retain the earlier schedule on both year keys: official IRD
https://www.ird.gov.hk/eng/pdf/sd_pty_rates.pdf (Last-Modified 29 May 2026), Part A(8):
"From 11 am on 22 February 2023 to 25 February 2025": "Does not exceed $3,000,000"
"$100"; "$3,000,000" to "$3,528,240": "$100+ 10% of excess over $3,000,000".
Part A(9), "From 26 February 2025 to 25 February 2026", retains the existing avd schedule.
The undated-input policy and the 2026 residential bands are unchanged. SDO s. 18A
requires every fractional dollar of duty to be reckoned as $1; the official IRD
historical rate table note (iii) publishes the ceiling rule from 1 July 1998.
The same rounding applies to the new 2026 residential marginal and upper bands.
-/

namespace CnhkGlobal.Y2026
open TaxKernel TaxKernel.Global CnhkGlobal.Property

def avd26 (p : Int) : Int :=
  if p ≤ 100000000 then avd p else if p ≤ 109574470 then 4250000 + divR .up (3 * (p - 100000000)) 10
  else divR .up (650 * p) BP

/-- The duty on purchase of kind `k`, value `p`, executed on `day` (none: undated); none = not booked. -/
def avdOn26 (k : AssetKind) (day : Option Nat) (p : Int) : Option Int :=
  match day with
  | some d => if d < 20260226 then avdOn (some d) p else if avd p == avd26 p then some (avd p) else if k == .home then some (avd26 p) else none
  | none => if avd p == avd26 p then some (avd p) else none

def avdFamilies26 : List Family :=
  [{ name := "4400 ad valorem stamp duty", covers := [.transactions],
     run := fun _ g _ => (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).filterMap fun (p, i) =>
       let v := max p.price p.assessed
       (avdOn26 p.kind (purDay g i) v).map fun d =>
         charge .transactions "Ad valorem stamp duty (Scale 2)" v id (fun _ => d) (event := s!"purchase {i + 1}")
           (statute := "SDO Cap. 117 Sch. 1 head 1 (1AAB) Scale 2 (as from 26 February 2025); from 26 February 2026 Scale 2 (l), (m) for residential property (Ord. 3 of 2026 s. 14: 6.5 % above $100,000,000)") }]

def avdNotes26 (g : CanonGlobal) : List String :=
  (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).filterMap fun (p, i) =>
    let v := max p.price p.assessed
    if (avdOn26 p.kind (purDay g i) v).isSome then none
    else some s!"4400 Ad valorem stamp duty: purchase {i + 1} above $100,000,000 (undated, or not marked as a home) from 26.2.2026: Scale 2 (residential, 6.5 %) or Scale 3 (4.25 %) not decided (grade C)"

-- both sides of $100,000,000 and $109,574,470; the 2025 scale up to $100,000,000 and before 26.2.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard avd26 100000000 == 4250000
#guard avd26 100000010 == 4250003
#guard avd26 109574470 == 7122341
#guard avd26 109574480 == 7122342
#guard avd26 200000000 == 13000000
#guard avd 200000000 == 8500000
#guard avd26 5000000 == avd 5000000
#guard avdOn26 .home (some 20260225) 200000000 == some 8500000
#guard avdOn26 .home (some 20260226) 200000000 == some 13000000
#guard avdOn26 .realEstate (some 20260226) 200000000 == none
#guard avdOn26 .realEstate (some 20260226) 50000000 == some 2125000
#guard avdOn26 .home none 200000000 == none

-- O3C literal pins: begin
-- provenance: statute (IRD AVD FAQ fetched 13.12.2026, law/hk_ird_avd_faq_20261213.htm, from 26.2.2026: "$100,000,001 to $109,574,470 | $4,250,000+30% of the excess over $100,000,000", above 6.5 %; expected values by hand)
-- 100,000,001 -> 4,250,000 + up(0.3) = 4,250,001; 109,574,471 -> up(6.5 % = 7,122,340.6) = 7,122,341
#guard avd26 100000001 == 4250001
#guard avd26 109574471 == 7122341
-- O3C literal pins: end

end CnhkGlobal.Y2026
