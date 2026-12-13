import AuGlobal.Property
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Australia (NSW) 2026 events: transfer duty (4400) (builder 4; research reviewer H errata, A)
Duties Act 1997 (NSW) s. 32 (rates unchanged) with the thresholds indexed from 1 July 2026 (Revenue NSW 2026/27):
$18,000 / $38,000 / $103,000 / $387,000 / $1,290,000, bases $225 / $525 / $1,662 / $11,602 / $52,237, premium (s. 32A)
above $3,870,000 ($194,137 + $7 per $100). A purchase dated before 1 July 2026 keeps the 2025-26 thresholds (`duty25`);
an undated ordinary household uses its declared income-year; premium date handling remains separate. Purchases in one arrangement are one dutiable transaction
(Duties Act s. 25; `AuGlobal.Property.aggregate`, builder 6, 22.11.2026). Surcharge purchaser duty on a foreign
person's home acquisition (s. 104U) is 9%, as on the 2025 key. Non-home purchases require residential status
before this surcharge is computed; they remain listed grade C.
-/

namespace AuGlobal.Y2026.Duty
open TaxKernel TaxKernel.Global AuGlobal.Property

def duty26 : TransferDuty := { duty with sched := Schedule.ofList [(0, 125), (18000, 150), (38000, 175), (103000, 350), (387000, 450), (1290000, 550)] }

-- provenance: property (well-formedness of the parameter record)
theorem duty26_valid : TaxKernel.Global.TransferDuty.wf duty26 = true := by decide
def dutyHome26 : TransferDuty := { dutyHome with sched := Schedule.ofList [(0, 125), (18000, 150), (38000, 175), (103000, 350), (387000, 450), (1290000, 550), (3870000, 700)] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHome26_valid : TaxKernel.Global.TransferDuty.wf dutyHome26 = true := by decide
def dutyHomeFH26 : TransferDuty := { dutyHome26 with firstHomeCap := 800000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyHomeFH26_valid : TaxKernel.Global.TransferDuty.wf dutyHomeFH26 = true := by decide
def dutyLandFH26 : TransferDuty := { duty26 with kinds := [.land], firstHomeCap := 350000 }

-- provenance: property (well-formedness of the parameter record)
theorem dutyLandFH26_valid : TaxKernel.Global.TransferDuty.wf dutyLandFH26 = true := by decide
def dutyReFH26 : TransferDuty := { duty26 with kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem dutyReFH26_valid : TaxKernel.Global.TransferDuty.wf dutyReFH26 = true := by decide

/-- The line's event date as yyyymmdd. -/
def eventDay (g : CanonGlobal) : Nat := (((eventDate g).replace "-" "").toNat?).getD 0

/-- Exact statutory duty in ticks (1/10000 AUD) on dutiable value `v` from Revenue NSW published bands. -/
def publishedTicks26 (bands : List (Int × Int × Int)) (v : Int) : Int :=
  let (lo, fixed, rate) := bands.foldl (fun acc row => if row.1 ≤ v then row else acc) (0, 0, 0)
  fixed * 10000 + rate * pos (v - lo)

/-- Published-band transfer duty for the 2026 key, including the First Home Buyers Assistance Scheme
sliding-scale concession under Duties Act 1997 (NSW) s. 78A(2) (homes over $800,000 and less than $1,000,000)
and s. 78A(2A) (vacant residential land over $350,000 and less than $450,000).
Foreign purchasers are excluded under s. 73(5).
Formula: `A = N - (D * (U - V) / S)`, where `N` is ordinary duty on dutiable value `V`, `D` is ordinary duty at
the full-exemption cap (`$800,000` home / `$350,000` land), `U` is the upper threshold (`$1,000,000` / `$450,000`),
and `S = U - cap` (`$200,000` / `$100,000`).
Source: Duties Act 1997 (NSW) ss. 73(5), 74(3), 78A(1)-(2A) (held au/law/nsw_duties_wb20250430.txt,
SHA256 37334d338f7d1cc6ba07b759ce0bcb7f797d5565623318b9ab5afcd68e1324d8) and Revenue NSW 2026-27 table
(https://www.nsw.gov.au/housing-and-construction/home-buying-assistance/first-home-buyers-assistance-scheme). -/
def publishedAmount26 (d : TransferDuty) (bands : List (Int × Int × Int)) (p : Purchase) : Int :=
  if d.amount p == 0 then 0 else
  let v := d.base p
  let nTicks := publishedTicks26 bands v
  let upper := if d.firstHomeCap == 800000 then 1000000 else if d.firstHomeCap == 350000 then 450000 else 0
  let ticks :=
    if p.firstHome && !p.nonResident && upper > 0 && v > d.firstHomeCap && v ≤ upper then
      let dTicks := publishedTicks26 bands d.firstHomeCap
      let span := upper - d.firstHomeCap
      nTicks - (dTicks * (upper - v)) / span
    else
      nTicks
  TaxKernel.Rule.unitHalfUp.ofTicks ticks

def publishedCharges26 (d : TransferDuty) (bands : List (Int × Int × Int))
    (ps : List Purchase) (statute : String) (level : Level := .central) : List Charge :=
  (ps.zipIdx.filter fun (p, _) => d.kinds.contains p.kind).map fun (p, i) =>
    let ordinary := publishedAmount26 d bands p
    let minimum := !p.nonResident && 0 < ordinary && ordinary < 20
    charge .transactions d.name p.price (fun _ => d.base p) (fun _ => if minimum then 20 else ordinary)
      (event := s!"purchase {i + 1}") (level := level)
      (statute := statute ++ "; s.33AD published base" ++ if minimum then "; s. 273 minimum $20" else "")

/-- s. 32 / 32A / 78A (1)-(2A) duty on dated transactions (`AuGlobal.Property.txns`: s. 25 groups joined):
2025-26 thresholds before 1 July 2026, 2026-27 thresholds from it. -/
def dutyOn26 (ts : List (Purchase × Nat)) : List Charge :=
  let st := "Duties Act 1997 (NSW) ss. 32, 32A, 33AC, 78A (1)-(2A)"
  let pre := (ts.filter (·.2 < 20260701)).map (·.1)
  let post := (ts.filter (·.2 ≥ 20260701)).map (·.1)
  let st25 := st ++ " (thresholds from 1 July 2025)"
  let st26 := st ++ " (thresholds from 1 July 2026, Revenue NSW 2026/27)"
  publishedCharges26 dutyHomeFH25 publishedHome25 (pre.filter fhEligible) st25 (level := .state) ++ publishedCharges26 dutyLandFH25 published25 (pre.filter fhEligible) st25 (level := .state)
  ++ publishedCharges26 dutyReFH25 published25 (pre.filter fhEligible) st25 (level := .state)
  ++ publishedCharges26 dutyHome25 publishedHome25 (pre.filter (!fhEligible ·)) st25 (level := .state) ++ publishedCharges26 duty25 published25 (pre.filter (!fhEligible ·)) st25 (level := .state)
  ++ publishedCharges26 dutyHomeFH26 publishedHome26 (post.filter fhEligible) st26 (level := .state) ++ publishedCharges26 dutyLandFH26 published26 (post.filter fhEligible) st26 (level := .state)
  ++ publishedCharges26 dutyReFH26 published26 (post.filter fhEligible) st26 (level := .state)
  ++ publishedCharges26 dutyHome26 publishedHome26 (post.filter (!fhEligible ·)) st26 (level := .state) ++ publishedCharges26 duty26 published26 (post.filter (!fhEligible ·)) st26 (level := .state)
def dutyF26 : Family :=
  { name := "4400 transfer duty (NSW)", covers := [.transactions],
    run := fun _ g _ =>
      let regular := dutyOn26 (txns26 g)
      -- Duties Act 1997 (NSW) s. 273 (1)-(2): "the amount of duty chargeable is $20".
      -- Same minimum as the 2025 key; source as in force 2025-04-30:
      -- https://legislation.nsw.gov.au/view/html/inforce/2025-04-30/act-1997-123
      -- Held: au/law/nsw_duties_wb20250430.txt, SHA256
      -- 37334d338f7d1cc6ba07b759ce0bcb7f797d5565623318b9ab5afcd68e1324d8.
      -- Ordinary resident transactions; first-home exemptions remain zero.
      let ordinary := if g.purchases.all (fun p => !p.nonResident) then
        regular.map (fun c => if 0 < c.due && c.due < 20 then
          { c with due := 20, gross := 20, statute := c.statute ++ "; s. 273 minimum $20" } else c)
        else regular
      -- Duties Act 1997 (NSW) s. 104U(1): "at a rate of 9% of the dutiable value".
      -- Held official Act 2025-04-30, SHA256 37334d338f7d1cc6ba07b759ce0bcb7f797d5565623318b9ab5afcd68e1324d8;
      -- s. 104U legislative history read through the held 2026-05-05 capture: no amendment after 2024 No 38.
      -- Revenue NSW, updated 20 August 2026, confirms current 9% and its $90,000 surcharge on a $1m home:
      -- https://www.revenue.nsw.gov.au/taxes-duties-levies-royalties/transfer-duty/surcharge-purchaser-duty/what-is-surcharge-purchaser-duty
      -- SHA256 a0fc6a80f3cca2cf059c90702fa1424c93fbae8e8191041cba9667b9728bce11.
      -- `nonResident` is the declared foreign-person status for the purchaser; home means residential property.
      -- The purchase price represents that purchaser's acquired interest; non-home residential status is not inferred.
      ordinary ++ ({ surcharge with kinds := [.home] } : TransferDuty).charges
        (foreignHomes g) "Duties Act 1997 (NSW) ss.104U(1),104Z(1) (9%)" (level := .state) }

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.nonResident && p.kind != .home) then
    ["4400 Surcharge purchaser duty (NSW): non-home residential status not specified (grade C)"] else [])
  ++ (if (txns g).any (fun (p, d) => d.isNone && !ordinaryAssessment g p) then
    ["transfer duty: potential s.32A premium assessment needs execution date; event-date fallback retained (B)"] else [])
  ++ (if g.purchases.any (fun p => duty.kinds.contains p.kind || dutyHome.kinds.contains p.kind) then
    ["published transfer-duty calculation uses nearest whole-AUD output; global currency fields do not carry full cent amounts"] else [])
  ++ valuationNotes g
  ++ aggNotes g

-- 2026/27 bases: $225 at 18 000, $525 at 38 000, $11,602.50 at 387 000 (Revenue NSW)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty26.amount { kind := .land, price := 18000 } == 225
#guard duty26.amount { kind := .land, price := 38000 } == 525
-- a home of $1,000,100: 2026/27 $39,192 (2025-26 $39,417)
#guard dutyHome26.amount { kind := .home, price := 1000100 } == 39192
#guard dutyHome25.amount { kind := .home, price := 1000100 } == 39417
-- premium band above $3,870,000: $194,137.50 + 7 % of 130 050
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyHome26.amount { kind := .home, price := 4000050 } == 203241
#guard dutyHomeFH26.amount { kind := .home, price := 800000, firstHome := true } == 0

/-- Duty booked on dated transactions (guards). -/
def at0 (ts : List (Purchase × Option Nat)) : List (Purchase × Nat) := ts.map fun (p, d) => (p, d.getD 0)
def dueOn26 (ts : List (Purchase × Nat)) : Int := isum ((dutyOn26 ts).map (·.due))
def splitEq26 (k : AssetKind) (v : Int) (d : Nat) : Bool :=
  dueOn26 ((txnsOf [({ kind := k, price := v / 2 }, some d, "x"), ({ kind := k, price := v - v / 2 }, some d, "x")]).map fun (p, e) => (p, e.getD d))
    == dueOn26 [(up100 { kind := k, price := v }, d)]
-- s. 25: both sides of every 2026-27 threshold, and of the 2025-26 ones before 1 July 2026, and of both premium thresholds
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [18000, 38000, 103000, 387000, 1290000].all fun t => splitEq26 .land t 20260801 && splitEq26 .land (t + 100) 20260801
#guard [17000, 37000, 99000, 372000, 1240000].all fun t => splitEq26 .land t 20260301 && splitEq26 .land (t + 100) 20260301
#guard splitEq26 .home 3870000 20260801 && splitEq26 .home 3870100 20260801 && splitEq26 .home 3721000 20260301 && splitEq26 .home 3721100 20260301
-- theory 2026 case: A$10,867,400 home as two halves on 1.7.2026: one arrangement 683,955; separate purchases 2 x 303,596
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 5433700 }, some 20260701, "a"), ({ kind := .home, price := 5433700 }, some 20260701, "a")])) == 683955
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 5433700 }, some 20260701, ""), ({ kind := .home, price := 5433700 }, some 20260701, "")])) == 607192
-- s. 25 (4A): parts dated 10.7.2026 and 20.6.2026 take the 2025-26 thresholds; both after 1.7.2026 the 2026-27 ones
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 500100 }, some 20260710, "a"), ({ kind := .home, price := 500000 }, some 20260620, "a")])) == 39417
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 500100 }, some 20260710, "a"), ({ kind := .home, price := 500000 }, some 20260720, "a")])) == 39192
-- s. 78A (1)-(2A) on the aggregate value and sliding-scale concessions (2025-26 and 2026-27)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a"), ({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a")])) == 0
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a"), ({ kind := .home, price := 400100, firstHome := true }, some 20260801, "a")])) == 20
#guard dueOn26 [({ kind := .home, price := 860000, firstHome := true }, 20250915)] == 11824
#guard dueOn26 [({ kind := .home, price := 1000000, firstHome := true }, 20250915)] == 39412
#guard dueOn26 [({ kind := .home, price := 850000, firstHome := true }, 20260801)] == 9797
#guard dueOn26 [({ kind := .home, price := 900000, firstHome := true }, 20260801)] == 19594
#guard dueOn26 [({ kind := .home, price := 950000, firstHome := true }, 20260801)] == 29390
#guard dueOn26 [({ kind := .home, price := 990000, firstHome := true }, 20260801)] == 37228
#guard dueOn26 [({ kind := .home, price := 1000000, firstHome := true }, 20260801)] == 39187
#guard dueOn26 [({ kind := .land, price := 350000, firstHome := true }, 20260801)] == 0
#guard dueOn26 [({ kind := .land, price := 370000, firstHome := true }, 20260801)] == 2761
#guard dueOn26 [({ kind := .land, price := 390000, firstHome := true }, 20260801)] == 5553
#guard dueOn26 [({ kind := .land, price := 450000, firstHome := true }, 20260801)] == 14437

end AuGlobal.Y2026.Duty

-- B8 statute tests: begin
/- B8 (wrong-number detection): Duties Act 1997 (NSW) s. 32, thresholds for 2026/27 (Revenue NSW "Current thresholds and
rates", law/revenue_nsw_thresholds_rates_2026-27_b8_20261212.html): $1,662 + $3.50 per $100 over $103,000; $11,602 + $4.50
over $387,000; $52,237 + $5.50 over $1,290,000 (values whose duty is a whole number of dollars): 103,000 -> 1,662; 103,200
-> 1,669; 200,000 -> 5,057; 387,000 -> 11,602; 500,000 -> 16,687; 1,290,000 -> 52,237; 2,000,000 -> 91,287. -/
-- provenance: statute (Duties Act 1997 (NSW) s. 32 as indexed for 2026/27, law/revenue_nsw_thresholds_rates_2026-27_b8_20261212.html)
#guard [103000, 103200, 200000, 387000, 500000, 1290000, 2000000].map (fun p => AuGlobal.Y2026.Duty.duty26.amount { kind := .land, price := p }) == [1662, 1669, 5057, 11602, 16687, 52237, 91287]
-- B8 statute tests: end

-- MQ6 statute tests: begin
/- MQ6 (B8 lead "50 cents above s. 32 at odd $100 steps", settled; model right). Duties Act 1997 (NSW) s. 32 (1) (law/
nsw_duties_wb20250430.txt): duty = the base amount of the threshold range + the fixed rate "for every $100 (or part)" above
its minimum threshold; s. 33AD (1)-(3): each base amount is the sum of the fixed rate amounts of the preceding ranges
"rounded to the nearest dollar (and an amount of 50 cents is to be rounded down)"; s. 33AF: 2026/27 thresholds and bases
as published (law/revenue_nsw_thresholds_rates_2026-27_b8_20261212.html): $1,662 = 225 + 300 + 1,137.50 rounded down,
$11,602 (11,602.50), $52,237 (52,237.50), premium $194,137 (194,137.50). The Act sets no rounding of the duty itself; Revenue
NSW's calculator (landsalesimple.php, execution date 1.8.2026, land, $103,100, run on 12.12.2026) shows "Purchase duty:
$1,665.50". The booked path (dutyOn26 -> publishedAmount26 on published26 / publishedHome26) computes exactly that amount
in ticks (1/10000 AUD) and rounds it half up to the whole dollar only because Charge amounts are whole currency units
(the 50 cents of B8's lead); `duty26.amount`, which accumulates the unrounded marginal amounts, is used there only as a
zero test. By hand (ticks): 18,100 -> 225 + 1.50 = 226.50; 38,100 -> 525 + 1.75 = 526.75; 103,100 -> 1,662 + 3.50 =
1,665.50; 103,200 -> 1,669.00; 387,100 -> 11,602 + 4.50 = 11,606.50; 1,290,100 -> 52,237 + 5.50 = 52,242.50; home
3,870,100 -> 194,137 + 7 = 194,144.00; booked: 103,100 -> 1,666 (half up), 103,200 -> 1,669, 387,100 -> 11,607. -/
-- provenance: statute (Duties Act 1997 (NSW) ss. 32 (1), 33AD (3), 2026/27 published bases, law/nsw_duties_wb20250430.txt, law/revenue_nsw_thresholds_rates_2026-27_b8_20261212.html; Revenue NSW calculator 12.12.2026)
#guard [18100, 38100, 103100, 103200, 387100, 1290100].map (AuGlobal.Y2026.Duty.publishedTicks26 AuGlobal.Property.published26) ==
  [2265000, 5267500, 16655000, 16690000, 116065000, 522425000]
#guard AuGlobal.Y2026.Duty.publishedTicks26 AuGlobal.Property.publishedHome26 3870100 == 1941440000
#guard [103100, 103200, 387100].map (fun p => AuGlobal.Y2026.Duty.dueOn26 [({ kind := .land, price := p }, 20260801)]) == [1666, 1669, 11607]
-- MQ6 statute tests: end
