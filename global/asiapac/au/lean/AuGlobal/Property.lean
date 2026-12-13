import AuGlobal.Pit
import AuGlobal.ResidentialLand
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Australia 2025 (NSW): land tax and transfer duty (4100, 4400)
(B: thresholds indexed annually, as published by Revenue NSW.) Land Tax Act 1956 (NSW) s. 9: $100 + 1.6 % of land value above
the $1,075,000 threshold, 2 % above the premium threshold $6,571,000 (`landTax`); the principal place of residence is exempt
(homes not taxed). Duties Act 1997 (NSW) s. 32: $1.25 per $100 to $17,000, $1.50 to $36,000, $1.75 to $97,000, $3.50 to
$364,000, $4.50 to $1,212,000, $5.50 above (marginal); s. 104N surcharge purchaser duty for foreign persons 8 %.

FT review (2026-11-21, third pass). Duties Act 1997 (NSW), Internet Archive copy of legislation.nsw.gov.au "whole/html/inforce/
current/act-1997-123" captured 2025-04-30 (`au/law/nsw_duties_wb20250430.txt`; the live site answers 403 to scripts):
* **s. 32 (4), Div. 3 ss. 33AB-33AD**: the s. 32 thresholds (2019: $14,000, $30,000, $81,000, $304,000, $1,013,000) are
  "adjustable amounts", multiplied each 1 July by A/B (Sydney CPI, March quarter of the preceding year over March 2019, to
  3 decimals) and rounded to the nearest $1,000. The model's thresholds are those amounts at A/B = 1.196 (Revenue NSW's
  published values, not re-derived: the Sydney CPI series and the s. 33AF notice for 2025-26 were not read; B).
* **s. 32A (1), (2C)**: residential land above $3,040,000 (an adjustable amount: at the same A/B, $3,636,000) bears "the
  premium base amount plus $7 for every $100, or part" above it: a 7 % marginal band, now applied to homes.
* **s. 104U (1)**: surcharge purchaser duty "at a rate of 9% of the dutiable value" (was 8 % in the model).
* **s. 78A (1)**: an approved first home buyer pays no duty where the dutiable value is "not more than (a) $800,000 if the
  property has a private dwelling built on it, or (b) $350,000 if the property comprises a vacant block of residential
  land"; **s. 73 (5)**: a purchaser "is not eligible unless the person is an Australian citizen or a permanent resident"
  (a `nonResident` buyer is read as not eligible). The s. 78A (2), (2A) concession above those amounts (to $1,000,000 /
  $450,000) is a formula printed as an image in the capture: listed, not computed.
* **s. 32 (1)** charges "$1.25 for every $100 (or part)" of the dutiable value and, in the higher ranges, "for every $100
  (or part) by which the dutiable value exceeds the minimum threshold amount": the value is taken up to the next $100
  for the s. 32 / s. 32A schedule (the thresholds are multiples of $1,000, so this is the same per range). The base
  amounts (s. 33AD (3): nearest dollar, 50 cents down) differ from the marginal sums by at most 50 cents. Surcharge
  purchaser duty (Chapter 2A, s. 104U) is charged on the dutiable value itself, as its own charge.
Session 11 (year in force): the Div. 3 thresholds are re-indexed every 1 July. Revenue NSW "Transfer duty" page, Internet
Archive 2025-06-21 ("From 1 July 2024": $17,000 / $36,000 / $97,000 / $364,000 / $1,212,000; premium over $3,636,000) and
2025-09-15 ("From 1 July 2025": $17,000 / $37,000 / $99,000 / $372,000 / $1,240,000; premium over $3,721,000)
(`au/law/au_revnsw_transfer_duty_wb*.html`). The schedule is taken by the purchase record's `"date"`; an undated purchase
above $36,000 (where the two schedules differ) books no s. 32 / 32A duty and is listed (grade C); the s. 104U surcharge (9 %)
is the same in both years. Duties Act s. 25: purchases in one arrangement are one dutiable transaction (`aggregate`,
builder 6, 22.11.2026).
-/

namespace AuGlobal.Property
open TaxKernel TaxKernel.Global

def landTax (v : Int) : Int :=
  if v ≤ 1075000 then 0 else 100 + divR .down (160 * (min v 6571000 - 1075000)) BP + divR .down (200 * pos (v - 6571000)) BP
def landF : Family :=
  { name := "4100 land tax (NSW)", covers := [.propertyRecurrent],
    run := fun _ g _ => let v := isum ((g.assets.filter fun a => a.kind == .land || a.kind == .realEstate).map (·.statutoryValue))
      (if v ≤ 0 then [] else [charge .propertyRecurrent "Land tax (NSW)" v id landTax (level := .state) (statute := "Land Tax Act 1956 (NSW) s. 9; Land Tax Management Act 1956")]) ++ ResidentialLand.charges g }
/-- s. 32 general rate (thresholds as indexed under Div. 3) and s. 104U (1) surcharge purchaser duty 9 %. -/
def duty : TransferDuty :=
  { name := "Transfer duty (NSW)", sched := Schedule.ofList [(0, 125), (17000, 150), (36000, 175), (97000, 350), (364000, 450), (1212000, 550)], kinds := [.realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty_valid : TaxKernel.Global.TransferDuty.wf duty = true := by decide
/-- residential land (homes): s. 32 plus the s. 32A premium band, $7 per $100 above $3,040,000 as indexed ($3,636,000). -/
def dutyHome : TransferDuty :=
  { name := "Transfer duty (NSW)", sched := Schedule.ofList [(0, 125), (17000, 150), (36000, 175), (97000, 350), (364000, 450), (1212000, 550), (3636000, 700)], kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHome_valid : TaxKernel.Global.TransferDuty.wf dutyHome = true := by decide
/-- Chapter 2A, s. 104U (1): surcharge purchaser duty, 9 % of the dutiable value (foreign persons). -/
def surcharge : TransferDuty := { name := "Surcharge purchaser duty (NSW)", sched := Schedule.flat 0, nonResidentBp := 900 }

-- provenance: property (well-formedness of the parameter record)
theorem surcharge_valid : TaxKernel.Global.TransferDuty.wf surcharge = true := by decide
/-- Ordinary direct purchases: DutiesAct1997(NSW)s.21(1), "the greater of" the
consideration and "the unencumbered value". Input price includes non-monetary consideration
and assumed liabilities; assessed is declared unencumbered value at the liability date.
Special foreclosure/lease/business/partnership valuations under21(2)-(5) are separate inputs/categories.
Official held Act2025-04-30 SHA25637334d338f7d1cc6ba07b759ce0bcb7f797d5565623318b9ab5afcd68e1324d8;
https://legislation.nsw.gov.au/view/html/inforce/2025-04-30/act-1997-123.
RevenueNSW2026/27 example dated06October2026 confirms300000 consideration,450000 market value,
450000 dutiable value,14437 duty; publisherSHA2563858b929c41f78bc659edb353c96dabe6515d23b3ebe7d1987b6d39af410a4a3. -/
def declaredDutiableValue (p : Purchase) : Int :=
  if p.assessed ≥ 0 then max p.price p.assessed else p.price

/-- s.78A(2)/(2A): partial home concession above "$800,000" through "$1,000,000";
land above "$350,000" through "$450,000". Its equation remains unread. -/
def partialBuyerValue (p : Purchase) : Bool :=
  let v := declaredDutiableValue p
  p.firstHome && !p.nonResident &&
    (if p.kind == .home then 800000 < v && v < 1000000
     else if p.kind == .land then 350000 < v && v < 450000 else false)

/-- This valuation change covers ordinary assessments/full exemptions. The separate
partial-first-home value/concession path remains unchanged and disclosed until read. -/
def assessmentValue (p : Purchase) : Int :=
  if partialBuyerValue p then p.price else declaredDutiableValue p

/-- s.32(1) "for every $100 (or part)": ceil the selected dutiable value after s.21/s.25. -/
def up100 (p : Purchase) : Purchase :=
  -- Duties Act 1997 (NSW) s.74(3): dutiable value "must be less than"
  -- "$1,000,000" for a dwelling / "$450,000" for vacant residential land.
  -- Check s.21 value before s.32 rounding; fixed eligibility limits apply to both year keys.
  let v := declaredDutiableValue p
  let atLimit := (p.kind == .home && v ≥ 1000000) || (p.kind == .land && v ≥ 450000)
  let q := { p with firstHome := p.firstHome && !atLimit }
  { q with price := (assessmentValue q + 99) / 100 * 100 }

/-- s.104Z(1) adopts Chapter2Part2 valuation;104Z(3) excludes s.25 aggregation.
s.104U(1) charges9% on the acquired residential-related interest's dutiable value.
Home identifies residential property; non-home residential classification is not inferred. -/
def foreignHomes (g : CanonGlobal) : List Purchase :=
  (g.purchases.filter fun p => p.nonResident && p.kind == .home).map fun p =>
    { p with price := declaredDutiableValue p }

/-- s. 78A (1): approved first home buyers (citizens or permanent residents, s. 73 (5)): no duty to $800,000 (dwelling) / $350,000 (vacant land). -/
def dutyHomeFH : TransferDuty := { dutyHome with firstHomeCap := 800000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHomeFH_valid : TaxKernel.Global.TransferDuty.wf dutyHomeFH = true := by decide
def dutyLandFH : TransferDuty := { duty with kinds := [.land], firstHomeCap := 350000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyLandFH_valid : TaxKernel.Global.TransferDuty.wf dutyLandFH = true := by decide
def dutyReFH : TransferDuty := { duty with kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyReFH_valid : TaxKernel.Global.TransferDuty.wf dutyReFH = true := by decide
def fhEligible (p : Purchase) : Bool := p.firstHome && !p.nonResident
def dutyF24 : Family :=
  { name := "4400 transfer duty (NSW)", covers := [.transactions],
    run := fun _ g _ =>
      let st := "Duties Act 1997 (NSW) ss. 32, 32A, 33AC, 78A (1), 104U (1)"
      let ps := g.purchases.map up100
      let fh := ps.filter fhEligible
      let other := ps.filter (fun p => !fhEligible p)
      dutyHomeFH.charges fh st (level := .state) ++ dutyLandFH.charges fh st (level := .state) ++ dutyReFH.charges fh st (level := .state)
      ++ dutyHome.charges other st (level := .state) ++ duty.charges other st (level := .state)
      ++ surcharge.charges (g.purchases.filter (·.nonResident)) "Duties Act 1997 (NSW) s. 104U (1) (9 %)" (level := .state) }

/-- 2025-26 thresholds (from 1 July 2025; Revenue NSW, Internet Archive 2025-09-15). -/
def duty25 : TransferDuty := { duty with sched := Schedule.ofList [(0, 125), (17000, 150), (37000, 175), (99000, 350), (372000, 450), (1240000, 550)] }

-- provenance: property (well-formedness of the parameter record)
theorem duty25_valid : TaxKernel.Global.TransferDuty.wf duty25 = true := by decide
def dutyHome25 : TransferDuty := { dutyHome with sched := Schedule.ofList [(0, 125), (17000, 150), (37000, 175), (99000, 350), (372000, 450), (1240000, 550), (3721000, 700)] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHome25_valid : TaxKernel.Global.TransferDuty.wf dutyHome25 = true := by decide
def dutyHomeFH25 : TransferDuty := { dutyHome25 with firstHomeCap := 800000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHomeFH25_valid : TaxKernel.Global.TransferDuty.wf dutyHomeFH25 = true := by decide
def dutyLandFH25 : TransferDuty := { duty25 with kinds := [.land], firstHomeCap := 350000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyLandFH25_valid : TaxKernel.Global.TransferDuty.wf dutyLandFH25 = true := by decide
def dutyReFH25 : TransferDuty := { duty25 with kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyReFH25_valid : TaxKernel.Global.TransferDuty.wf dutyReFH25 = true := by decide

/-- NSW DutiesAct1997 s.33AD(3): "rounded to the nearest dollar (and an amount of
50 cents is to be rounded down)". Book the actual published bases, not unrounded
cumulative Schedule ticks. Official2024/25 and2025/26 annual publication held:
au/law/au_revnsw_transfer_duty_wb20250915051152.html SHA256a94ca170b23eb98c44533440dd158c859bcbff8cdebc8eeae0b31fef217a5810.
Official2026/27 publication updated in2026, fetched2026-11-27:
https://www.revenue.nsw.gov.au/taxes-duties-levies-royalties/transfer-duty/understanding-transfer-duty/calculate-transfer-duty
SHA2563858b929c41f78bc659edb353c96dabe6515d23b3ebe7d1987b6d39af410a4a3. -/
def published24 : List (Int × Int × Int) := [
  -- FY2024/2025: "$1.25 for every $100 (minimum $20)".
  (0, 0, 125),
  -- FY2024/2025: "$212 plus $1.50 for every $100 over $17,000".
  (17000, 212, 150),
  -- FY2024/2025: "$497 plus $1.75 for every $100 over $36,000".
  (36000, 497, 175),
  -- FY2024/2025: "$1,564 plus $3.50 for every $100 over $97,000".
  (97000, 1564, 350),
  -- FY2024/2025: "$10,909 plus $4.50 for every $100 over $364,000".
  (364000, 10909, 450),
  -- FY2024/2025: "$49,069 plus $5.50 for every $100 over $1,212,000".
  (1212000, 49069, 550)
]
-- FY2024/2025: "Over $3,636,000"; "$182,389 plus $7.00 for every $100 over $3,636,000".
def publishedHome24 : List (Int × Int × Int) := published24 ++ [(3636000, 182389, 700)]
def published25 : List (Int × Int × Int) := [
  -- FY2025/2026: "$1.25 for every $100 (minimum $20)".
  (0, 0, 125),
  -- FY2025/2026: "$212 plus $1.50 for every $100 over $17,000".
  (17000, 212, 150),
  -- FY2025/2026: "$512 plus $1.75 for every $100 over $37,000".
  (37000, 512, 175),
  -- FY2025/2026: "$1,597 plus $3.50 for every $100 over $99,000".
  (99000, 1597, 350),
  -- FY2025/2026: "$11,152 plus $4.50 for every $100 over $372,000".
  (372000, 11152, 450),
  -- FY2025/2026: "$50,212 plus $5.50 for every $100 over $1,240,000".
  (1240000, 50212, 550)
]
-- FY2025/2026: "Over $3,721,000"; "$186,667 plus $7.00 for every $100 over $3,721,000".
def publishedHome25 : List (Int × Int × Int) := published25 ++ [(3721000, 186667, 700)]
def published26 : List (Int × Int × Int) := [
  -- FY2026/2027: "$1.25 for every $100 (minimum $20)".
  (0, 0, 125),
  -- FY2026/2027: "$225 plus $1.50 for every $100 over $18,000".
  (18000, 225, 150),
  -- FY2026/2027: "$525 plus $1.75 for every $100 over $38,000".
  (38000, 525, 175),
  -- FY2026/2027: "$1,662 plus $3.50 for every $100 over $103,000".
  (103000, 1662, 350),
  -- FY2026/2027: "$11,602 plus $4.50 for every $100 over $387,000".
  (387000, 11602, 450),
  -- FY2026/2027: "$52,237 plus $5.50 for every $100 over $1,290,000".
  (1290000, 52237, 550)
]
-- FY2026/2027: "Over $3,870,000"; "$194,137 plus $7.00 for every $100 over $3,870,000".
def publishedHome26 : List (Int × Int × Int) := published26 ++ [(3870000, 194137, 700)]

def publishedAmount (d : TransferDuty) (bands : List (Int × Int × Int)) (p : Purchase) : Int :=
  if d.amount p == 0 then 0 else
  -- s.78A(2)/(2A): approved home "$800,000" to "$1,000,000", land "$350,000" to "$450,000".
  -- That separate concession equation remains unread; preserve its flagged existing path.
  -- This published-base correction supports ordinary/premium assessments and full exemptions.
  -- s.74(3) eligibility is checked before rounding in up100. A qualified value just
  -- below the upper limit may round to it; preserve that unresolved concession path.
  if p.firstHome && d.firstHomeCap ≥ 0 && p.price > d.firstHomeCap &&
      p.price ≤ (if d.firstHomeCap == 800000 then 1000000 else 450000) then d.amount p else
  let v := d.base p
  let (lo, fixed, rate) := bands.foldl (fun acc row => if row.1 ≤ v then row else acc) (0, 0, 0)
  -- Exact statutory ticks use the published base. The global field carries whole AUD;
  -- nearest-unit representation limits display error to50c. This is not s.33AD's base-rounding rule.
  TaxKernel.Rule.unitHalfUp.ofTicks (fixed * 10000 + rate * pos (v - lo))

def publishedCharges (d : TransferDuty) (bands : List (Int × Int × Int))
    (ps : List Purchase) (statute : String) (level : Level := .central) : List Charge :=
  (ps.zipIdx.filter fun (p, _) => d.kinds.contains p.kind).map fun (p, i) =>
    let ordinary := publishedAmount d bands p
    -- DutiesAct1997(NSW)s273(1)-(2): "less than $20 ... amount ... is $20",
    -- per taxable resident transaction, even on a line with another foreign purchase.
    -- Full exemptions remain zero; the foreign ordinary/surcharge interaction is separate.
    let minimum := !p.nonResident && 0 < ordinary && ordinary < 20
    charge .transactions d.name p.price (fun _ => d.base p) (fun _ => if minimum then 20 else ordinary)
      (event := s!"purchase {i + 1}") (level := level)
      (statute := statute ++ "; s.33AD published base" ++ if minimum then "; s. 273 minimum $20" else "")

/-- The date of purchase `i` (`"date"` on the input record), as yyyymmdd. -/
def purDay (g : CanonGlobal) (i : Nat) : Option Nat :=
  AdvanceTax.dayOfRecord ((TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null)
/-- The `arrangement` field of purchase `i` on the input record ("" when absent or null). -/
def purArr (g : CanonGlobal) (i : Nat) : String :=
  match ((TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null).getObjVal? TaxKernel.K.«arrangement».name with
  | .ok .null => ""
  | .ok (.str s) => s
  | .ok v => v.compress
  | .error _ => ""
/-- An undated purchase is charged s. 32 duty only at or below $36,000, where both years' schedules agree. -/
def sameBoth (p : Purchase) : Bool := p.price ≤ 36000
/-- The line's event date as yyyymmdd (kernel: the line's `date`, else 1 July of the tax year): key 2026's undated purchases. -/
def lineDay (g : CanonGlobal) : Nat := (((eventDate g).replace "-" "").toNat?).getD 0
/-- s.32A(2A): residential land below the premium threshold uses s.32.
This edit corrects ordinary s.32 assessments for the declared AU household income year.
Potential s.32A premium assessments require separate execution-date interpretation.
RevenueNSW annual publication: from1July2024 "Over $3,636,000"; from1July2025 "Over $3,721,000".
Held au/law/au_revnsw_transfer_duty_wb20250915051152.html SHA256
 a94ca170b23eb98c44533440dd158c859bcbff8cdebc8eeae0b31fef217a5810;
https://www.revenue.nsw.gov.au/taxes-duties-levies-royalties/transfer-duty -/
def ordinaryAssessment (g : CanonGlobal) (p : Purchase) : Bool :=
  p.kind != .home || p.price ≤ (if g.year == 2026 then 3721000 else 3636000)
/-- DutiesAct1997(NSW) ss.32,33AC(1) ordinary assessment. The AU household year
ends30June (Legacy:2025=2024-25,2026=2025-26). This is an input-period fallback;
explicit purchase/line dates take precedence. Premium date interpretation is separate. -/
def ordinaryDay (g : CanonGlobal) (p : Purchase) : Nat :=
  if g.entity == .household && g.household.year == g.year &&
      (g.year == 2025 || g.year == 2026) && (lineDate? g).isNone && ordinaryAssessment g p then
    g.household.year * 10000 + 630
  else lineDay g
/-- **s. 25 aggregation** (builder 6, 22.11.2026). Duties Act 1997 (NSW) as in force 30.4.2025 (`au/law/nsw_duties_wb20250430.txt`
l. 802-845); the NSW legislative history captured 5.5.2026 (`au/law/nsw_duties_lh_wb20260505.html`, latest version 3.12.2025)
lists no amendment of s. 25 after 2023 No 18. Dutiable transactions relating to separate items of, or parts of or interests
in, dutiable property, from the same transferor to the same transferee (or associated persons), that substantially form
one arrangement "are to be aggregated and treated as a single dutiable transaction" (s. 25 (1)); the dutiable value is the
sum of the parts' values (s. 25 (3)); duty paid on earlier parts is credited (s. 25 (4)), so the whole duty is booked once;
the rate is the one in force at the earliest part (s. 25 (4A)). Input: purchases with the same `arrangement` (any JSON
value) form one; they become one transaction at the first part's place, dated at the earliest dated part (all undated:
undated), a home if any part is one, a first home only if every part is, a non-resident's or an additional home if any part
is. Purchases without a common `arrangement` stay separate transactions (as in the s. 25 (2) exception: vacant allotments
bought by a licensed builder to build homes for sale). -/
def aggregate (xs : List (Purchase × Option Nat × String)) : List (Purchase × Option Nat) :=
  xs.zipIdx.filterMap fun ((p, d, a), i) =>
    if a == "" then some (p, d)
    else if (xs.take i).any (fun x => x.2.2 == a) then none
    else
      let grp := xs.filter (fun x => x.2.2 == a)
      let ps := grp.map (·.1)
      let days := grp.filterMap (·.2.1)
      let q : Purchase :=
        { p with
          price := isum (ps.map (·.price))
          -- s.25(3): "sum of the dutiable values ... as at the time" of each transaction.
          assessed := isum (ps.map declaredDutiableValue)
          kind := if ps.any (·.kind == .home) then .home else p.kind
          firstHome := ps.all (·.firstHome)
          nonResident := ps.any (·.nonResident)
          additionalHome := ps.any (·.additionalHome) }
      some (q, if days.isEmpty then none else some (days.foldl min (days.headD 0)))
/-- Dated transactions (s. 25 groups joined), each value taken up to the next $100 (s. 32 (1)). -/
def txnsOf (xs : List (Purchase × Option Nat × String)) : List (Purchase × Option Nat) :=
  (aggregate xs).map fun (p, d) => (up100 p, d)
/-- The line's dutiable transactions. -/
def rawTxns (g : CanonGlobal) : List (Purchase × Option Nat) :=
  aggregate (g.purchases.zipIdx.map fun (p, i) => (p, purDay g i, purArr g i))

def txns (g : CanonGlobal) : List (Purchase × Option Nat) :=
  (rawTxns g).map fun (p, d) => (up100 p, d)

def valuationNotes (g : CanonGlobal) : List String :=
  if (rawTxns g).any (fun (p, _) => partialBuyerValue p && declaredDutiableValue p > p.price) then
    ["partial first-home concession requires separate assessed-value handling; declared assessed value is not applied in that unresolved category"] else []
/-- s. 32 / 32A / 78A (1) duty: 2024-25 thresholds before 1 July 2025, 2025-26 thresholds from it; an undated transaction
only at or below $36,000 (`sameBoth`), else listed. -/
def dutyOn (ts : List (Purchase × Option Nat)) : List Charge :=
  let st := "Duties Act 1997 (NSW) ss. 32, 32A, 33AC, 78A (1), 104U (1)"
  let pre := (ts.filter fun (p, d) => d.any (· < 20250701) || (d.isNone && sameBoth p)).map (·.1)
  let post := (ts.filter fun (_, d) => d.any (· ≥ 20250701)).map (·.1)
  let st24 := st ++ " (thresholds from 1 July 2024)"
  let st25 := st ++ " (thresholds from 1 July 2025)"
  publishedCharges dutyHomeFH publishedHome24 (pre.filter fhEligible) st24 (level := .state) ++ publishedCharges dutyLandFH published24 (pre.filter fhEligible) st24 (level := .state)
  ++ publishedCharges dutyReFH published24 (pre.filter fhEligible) st24 (level := .state)
  ++ publishedCharges dutyHome publishedHome24 (pre.filter (!fhEligible ·)) st24 (level := .state) ++ publishedCharges duty published24 (pre.filter (!fhEligible ·)) st24 (level := .state)
  ++ publishedCharges dutyHomeFH25 publishedHome25 (post.filter fhEligible) st25 (level := .state) ++ publishedCharges dutyLandFH25 published25 (post.filter fhEligible) st25 (level := .state)
  ++ publishedCharges dutyReFH25 published25 (post.filter fhEligible) st25 (level := .state)
  ++ publishedCharges dutyHome25 publishedHome25 (post.filter (!fhEligible ·)) st25 (level := .state) ++ publishedCharges duty25 published25 (post.filter (!fhEligible ·)) st25 (level := .state)
def dutyF : Family :=
  { name := "4400 transfer duty (NSW)", covers := [.transactions],
    -- f33 (2026-11-26): an undated transaction takes the line's event date (the kernel's: the line's `date`, else
    -- 1 July of the tax year), as key 2026 does (`txns26`). Before, an undated purchase above $36,000 booked no duty at
    -- all: the heading was lost on every such line. Duties Act 1997 (NSW) s. 32 (1) charges the dutiable value at the
    -- thresholds as indexed under Div. 3 (ss. 33AB-33AD) for the financial year of the transaction; a missing date is
    -- not a ground of exemption.
    run := fun _ g _ =>
      let regular := dutyOn ((txns g).map fun (p, d) => (p, some (d.getD (ordinaryDay g p))))
      -- Duties Act 1997 (NSW) s. 273: minimum $20 on a taxable transaction.
      -- Held official text: au/law/nsw_duties_wb20250430.txt, s. 273 (1)-(2).
      -- https://legislation.nsw.gov.au/view/html/inforce/2025-04-30/act-1997-123
      -- Ordinary resident lines only; exempt charges remain zero. Foreign
      -- purchaser minimum/surcharge interaction requires separate treatment.
      let ordinary := if g.purchases.all (fun p => !p.nonResident) then
        regular.map (fun c => if 0 < c.due && c.due < 20 then { c with due := 20, gross := 20, statute := c.statute ++ "; s. 273 minimum $20" } else c)
        else regular
      ordinary ++ surcharge.charges (foreignHomes g) "Duties Act 1997 (NSW) s. 104U (1) (9 %)" (level := .state) }
/-- Key2026 transactions: ordinary undated households use their declared income-year; premium defaults need an execution date. -/
def txns26 (g : CanonGlobal) : List (Purchase × Nat) := (txns g).map fun (p, d) => (p, d.getD (ordinaryDay g p))
/-- A kind NSW transfer duty charges (home, real estate, land). -/
def dutiable (p : Purchase) : Bool := duty.kinds.contains p.kind || dutyHome.kinds.contains p.kind
/-- s. 25 notes for the line: each aggregated group, and several separate transactions. -/
def aggNotes (g : CanonGlobal) : List String :=
  let ix := (g.purchases.zipIdx.map fun (p, i) => (p, i, purArr g i)).filter fun x => dutiable x.1
  let arrs := ((ix.map (·.2.2)).filter (· != "")).eraseDups
  let groups := arrs.filterMap fun a => let ms := ix.filter (·.2.2 == a); if ms.length ≥ 2 then some ms else none
  let n := ((txns g).filter fun x => dutiable x.1).length
  (groups.map fun ms =>
    let nums := ", ".intercalate (ms.map fun m => toString (m.2.1 + 1))
    s!"transfer duty: purchases {nums} aggregated as one dutiable transaction (Duties Act 1997 (NSW) s. 25 (1), (3), (4A): duty on the sum at the earliest part's thresholds, booked once)")
  ++ (if n ≥ 2 then [s!"transfer duty: {n} dutiable transactions taxed separately; s. 25 aggregates parts of, or interests in, property from the same transferor in one arrangement: give such purchases the same arrangement value"] else [])

/-- Council rates on residential land (2 Dec 2026). City of Sydney, Operational Plan 2026/27 (the plan put to Council
on 29 June 2026, section "Rating structure": "The rating structure set out in the following table reflects the rates
made for 2026/27": "Residential rate – ordinary  $734.80 [minimum rate]  0.00101133 [ad valorem rates (in the $)]"; "we
calculate rates on individual assessments by applying an ad valorem (rate in the dollar) multiplier to each rateable
(unimproved) land value and subjecting it to a minimum amount". The land value is the asset's `assessed` value; where
it is not given the minimum rate is booked (the least a rateable residential assessment pays). Other councils make
their own rates; the stormwater and waste charges and the pensioner rebate are not inputs. In cents, then to dollars. -/
def councilRatesCents (assessed : Int) : Int :=
  max 73480 (if assessed < 0 then 0 else divR .down (101133 * assessed) 1000000)

def ratesF : Family :=
  { name := "4100 council rates (City of Sydney, residential ordinary rate)", covers := [.propertyRecurrent],
    run := fun _ g _ => (g.assets.filter fun a => a.kind == .home || a.kind == .realEstate).map fun a =>
      flatCharge .propertyRecurrent "Council rates: residential ordinary rate (City of Sydney 2026/27)"
        ((councilRatesCents a.assessed + 50) / 100) (base := if a.assessed < 0 then 0 else a.assessed) (level := .local)
        (statute := "Local Government Act 1993 (NSW); City of Sydney Operational Plan 2026/27, rates made for 2026/27: minimum $734.80, ad valorem 0.00101133 of the land value" ++ (if a.assessed < 0 then " (land value not given: the minimum rate)" else "")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard councilRatesCents (-1) == 73480 && councilRatesCents 2000000 == 202266 && councilRatesCents 500000 == 73480

def families : List Family := [landF, dutyF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home) then ["principal residence exempt from land tax; council rates not modelled"] else [])
  ++ (if g.purchases.any (fun p => p.firstHome) then ["first home buyers: s. 78A (1) exemption applied (to $800,000 dwelling, $350,000 vacant land; foreign buyers not eligible, s. 73 (5)); the s. 78A (2), (2A) concession above those amounts (to $1,000,000 / $450,000) not computed (full duty)"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .realEstate) then ["realEstate purchases taken as not residential land (no s. 32A premium rate)"] else [])
  ++ (if (txns g).any (fun (p, d) => d.isNone && !sameBoth p) then ["transfer duty: undated ordinary household assessments use the declared AU income-year schedule; potential s.32A premium assessments retain the event-date fallback and require an execution date (B)"] else [])
  ++ (if g.purchases.any (fun p => duty.kinds.contains p.kind || dutyHome.kinds.contains p.kind) then
    ["published transfer-duty calculation uses nearest whole-AUD output; global currency fields do not carry full cent amounts"] else [])
  ++ valuationNotes g
  ++ (if g.purchases.any (fun p => p.nonResident && p.kind != .home) then
    ["4400 surcharge purchaser duty: non-home residential status not supplied; surcharge not computed (grade C)"] else [])
  ++ aggNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax 2075000 == 16100
#guard dutyHome.amount { kind := .home, price := 1000000 } == 39530
-- s. 32A: 7 % above $3,636,000
#guard dutyHome.amount { kind := .home, price := 4636000 } == duty.amount { kind := .land, price := 3636000 } + 70000
#guard dutyHomeFH.amount { kind := .home, price := 800000, firstHome := true } == 0
#guard dutyHomeFH.amount { kind := .home, price := 800001, firstHome := true } == dutyHome.amount { kind := .home, price := 800001 }
#guard dutyLandFH.amount { kind := .land, price := 350000, firstHome := true } == 0
-- s. 104U: 9 % surcharge, its own charge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard surcharge.amount { kind := .home, price := 1000000, nonResident := true } == 90000
-- s. 32 (1): $33,233 is taken as $33,300: 212.50 + 163 x 1.50 = 457 (s. 33AD (3) base $212: 456.50)
#guard dutyHome.amount (up100 { kind := .home, price := 33233 }) == 457
#guard dutyHome25.amount { kind := .home, price := 1000000 } == 39412
#guard dutyHome25.amount { kind := .home, price := 4721000 } == duty25.amount { kind := .land, price := 3721000 } + 70000
#guard duty25.amount { kind := .land, price := 30000 } == duty.amount { kind := .land, price := 30000 }

/-- Duty booked on dated transactions (guards). -/
def dueOn (ts : List (Purchase × Option Nat)) : Int := isum ((dutyOn ts).map (·.due))
/-- Two parts of one property (kind `k`, value `v`, one arrangement, dated `d`) bear the whole property's duty. -/
def splitEq (k : AssetKind) (v : Int) (d : Nat) : Bool :=
  dueOn (txnsOf [({ kind := k, price := v / 2 }, some d, "x"), ({ kind := k, price := v - v / 2 }, some d, "x")])
    == dueOn [(up100 { kind := k, price := v }, some d)]
-- s. 25: both sides of every s. 32 threshold (2024-25 and 2025-26) and of the s. 32A premium threshold
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [17000, 36000, 97000, 364000, 1212000].all fun t => splitEq .land t 20250301 && splitEq .land (t + 100) 20250301
#guard [17000, 37000, 99000, 372000, 1240000].all fun t => splitEq .land t 20250801 && splitEq .land (t + 100) 20250801
#guard splitEq .home 3636000 20250301 && splitEq .home 3636100 20250301 && splitEq .home 3721000 20250801 && splitEq .home 3721100 20250801
-- without a common arrangement the halves stay separate transactions: two of $1,212,000 bear less than one of $2,424,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn (txnsOf [({ kind := .land, price := 1212000 }, some 20250301, ""), ({ kind := .land, price := 1212000 }, some 20250301, "")]) == 2 * publishedAmount duty published24 { kind := .land, price := 1212000 }
#guard dueOn (txnsOf [({ kind := .land, price := 1212000 }, some 20250301, "a"), ({ kind := .land, price := 1212000 }, some 20250301, "a")]) == publishedAmount duty published24 { kind := .land, price := 2424000 }
#guard duty.amount { kind := .land, price := 2424000 } > 2 * duty.amount { kind := .land, price := 1212000 }
-- s. 25 (4A): parts dated 10.7.2025 and 20.6.2025 take the 2024-25 thresholds; both after 1.7.2025 the 2025-26 ones
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn (txnsOf [({ kind := .home, price := 500100 }, some 20250710, "a"), ({ kind := .home, price := 500000 }, some 20250620, "a")]) == publishedAmount dutyHome publishedHome24 { kind := .home, price := 1000100 }
#guard dueOn (txnsOf [({ kind := .home, price := 500100 }, some 20250710, "a"), ({ kind := .home, price := 500000 }, some 20250720, "a")]) == 39417 -- s.33AD published base11152 yields39416.50; nearestwhole-AUD output39417.
#guard dutyHome.amount { kind := .home, price := 1000100 } != 39417
-- s. 78A (1) on the aggregate value: first-home parts to $800,000 free, $800,100 full duty
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20250801, "a"), ({ kind := .home, price := 400000, firstHome := true }, some 20250801, "a")]) == 0
#guard dueOn (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20250801, "a"), ({ kind := .home, price := 400100, firstHome := true }, some 20250801, "a")]) == dutyHome25.amount { kind := .home, price := 800100 }
-- undated: charged to $36,000 (both schedules agree), not above; undated parts aggregate first ($20,000 + $16,100)
#guard dueOn (txnsOf [({ kind := .land, price := 36000 }, none, "")]) == duty.amount { kind := .land, price := 36000 }
#guard dueOn (txnsOf [({ kind := .land, price := 36100 }, none, "")]) == 0
#guard dueOn (txnsOf [({ kind := .land, price := 20000 }, none, "a"), ({ kind := .land, price := 16100 }, none, "a")]) == 0
#guard dueOn (txnsOf [({ kind := .land, price := 20000 }, none, ""), ({ kind := .land, price := 16100 }, none, "")]) == duty.amount { kind := .land, price := 20000 } + duty.amount { kind := .land, price := 16100 }
-- an aggregate takes its earliest dated part's date
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (txnsOf [({ kind := .land, price := 20000 }, none, "a"), ({ kind := .land, price := 16100 }, some 20250901, "a"), ({ kind := .land, price := 5 }, some 20250801, "a")]).map (·.2) == [some 20250801]

end AuGlobal.Property

-- B2 statute tests: begin (expected values hand-computed from the Revenue NSW tables saved in au/law/au_revnsw_transfer_duty_wb*.html and the land tax rule quoted above; not the model's output)
-- provenance: statute (Land Tax Act 1956 (NSW) s. 9 for 2025: "$100 + 1.6 % of land value above the $1,075,000 threshold, 2 % above the premium threshold $6,571,000", quoted): land value 1,075,000 / 1,075,100 / 6,571,000 / 6,571,100
#guard AuGlobal.Property.landTax 1075000 == 0
#guard AuGlobal.Property.landTax 1075100 == 101
#guard AuGlobal.Property.landTax 6571000 == 88036
#guard AuGlobal.Property.landTax 6571100 == 88038
-- provenance: statute (Duties Act 1997 (NSW) s. 32 as published by Revenue NSW "From 1 July 2024": "$10,909 plus $4.50 for every $100 over $364,000", "$49,069 plus $5.50 for every $100 over $1,212,000"; premium "$182,389 plus $7.00 for every $100 over $3,636,000"; "From 1 July 2025": "$11,152 plus $4.50 ... over $372,000", "$50,212 plus $5.50 ... over $1,240,000", "$186,667 plus $7.00 ... over $3,721,000", quoted): values at the band starts and $100 above
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.duty AuGlobal.Property.published24 ({ kind := .realEstate, price := 364000 } : TaxKernel.Global.Purchase) == 10909
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.duty AuGlobal.Property.published24 ({ kind := .realEstate, price := 1212000 } : TaxKernel.Global.Purchase) == 49069
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.duty AuGlobal.Property.published24 ({ kind := .realEstate, price := 1212100 } : TaxKernel.Global.Purchase) == 49075
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.dutyHome AuGlobal.Property.publishedHome24 ({ kind := .home, price := 3636000 } : TaxKernel.Global.Purchase) == 182389
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.dutyHome AuGlobal.Property.publishedHome24 ({ kind := .home, price := 3636100 } : TaxKernel.Global.Purchase) == 182396
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.duty25 AuGlobal.Property.published25 ({ kind := .realEstate, price := 372000 } : TaxKernel.Global.Purchase) == 11152
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.duty25 AuGlobal.Property.published25 ({ kind := .realEstate, price := 1240000 } : TaxKernel.Global.Purchase) == 50212
#guard AuGlobal.Property.publishedAmount AuGlobal.Property.dutyHome25 AuGlobal.Property.publishedHome25 ({ kind := .home, price := 3721000 } : TaxKernel.Global.Purchase) == 186667
-- B2 statute tests: end
