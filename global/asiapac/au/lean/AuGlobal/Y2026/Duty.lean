import AuGlobal.Property
import TaxKernel.Global2

/-!
# Australia (NSW) 2026 events: transfer duty (4400)
Duties Act 1997 (NSW) s. 32 (rates unchanged) with the thresholds indexed from 1 July 2026 (Revenue NSW 2026/27):
$18,000 / $38,000 / $103,000 / $387,000 / $1,290,000, bases $225 / $525 / $1,662 / $11,602 / $52,237, premium (s. 32A)
above $3,870,000 ($194,137 + $7 per $100). A purchase dated before 1 July 2026 keeps the 2025-26 thresholds (`duty25`);
an undated ordinary household uses its declared income-year; premium date handling remains separate. Purchases in one arrangement are one dutiable transaction
(Duties Act s. 25; `AuGlobal.Property.aggregate`, 22.11.2026). Surcharge purchaser duty on a foreign
person's home acquisition (s. 104U) is 9%, as on the 2025 key. Non-home purchases require residential status
before this surcharge is computed; they remain listed incomplete.
-/

namespace AuGlobal.Y2026.Duty
open TaxKernel TaxKernel.Global AuGlobal.Property

def duty26 : TransferDuty := { duty with sched := Schedule.ofList [(0, 125), (18000, 150), (38000, 175), (103000, 350), (387000, 450), (1290000, 550)] }
def dutyHome26 : TransferDuty := { dutyHome with sched := Schedule.ofList [(0, 125), (18000, 150), (38000, 175), (103000, 350), (387000, 450), (1290000, 550), (3870000, 700)] }
def dutyHomeFH26 : TransferDuty := { dutyHome26 with firstHomeCap := 800000 }
def dutyLandFH26 : TransferDuty := { duty26 with kinds := [.land], firstHomeCap := 350000 }
def dutyReFH26 : TransferDuty := { duty26 with kinds := [.realEstate] }

/-- The line's event date as yyyymmdd. -/
def eventDay (g : CanonGlobal) : Nat := (((eventDate g).replace "-" "").toNat?).getD 0

/-- s. 32 / 32A / 78A (1) duty on dated transactions (`AuGlobal.Property.txns`: s. 25 groups joined): 2025-26 thresholds
before 1 July 2026, 2026-27 thresholds from it. -/
def dutyOn26 (ts : List (Purchase × Nat)) : List Charge :=
  let st := "Duties Act 1997 (NSW) ss. 32, 32A, 33AC, 78A (1)"
  let pre := (ts.filter (·.2 < 20260701)).map (·.1)
  let post := (ts.filter (·.2 ≥ 20260701)).map (·.1)
  let st25 := st ++ " (thresholds from 1 July 2025)"
  let st26 := st ++ " (thresholds from 1 July 2026, Revenue NSW 2026/27)"
  publishedCharges dutyHomeFH25 publishedHome25 (pre.filter fhEligible) st25 (level := .state) ++ publishedCharges dutyLandFH25 published25 (pre.filter fhEligible) st25 (level := .state)
  ++ publishedCharges dutyReFH25 published25 (pre.filter fhEligible) st25 (level := .state)
  ++ publishedCharges dutyHome25 publishedHome25 (pre.filter (!fhEligible ·)) st25 (level := .state) ++ publishedCharges duty25 published25 (pre.filter (!fhEligible ·)) st25 (level := .state)
  ++ publishedCharges dutyHomeFH26 publishedHome26 (post.filter fhEligible) st26 (level := .state) ++ publishedCharges dutyLandFH26 published26 (post.filter fhEligible) st26 (level := .state)
  ++ publishedCharges dutyReFH26 published26 (post.filter fhEligible) st26 (level := .state)
  ++ publishedCharges dutyHome26 publishedHome26 (post.filter (!fhEligible ·)) st26 (level := .state) ++ publishedCharges duty26 published26 (post.filter (!fhEligible ·)) st26 (level := .state)
def dutyF26 : Family :=
  { name := "4400 transfer duty (NSW)", covers := [.transactions],
    run := fun _ g _ =>
      let regular := dutyOn26 (txns26 g)
      -- Duties Act 1997 (NSW) s. 273 (1)-(2): "the amount of duty chargeable is $20".
      -- Same minimum as the 2025 key; source as in force 2025-04-30:
      -- https://legislation.nsw.gov.au/view/html/inforce/2025-04-30/act-1997-123
      -- Held:, SHA256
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
    ["4400 Surcharge purchaser duty (NSW): non-home residential status not specified (incomplete)"] else [])
  ++ (if (txns g).any (fun (p, d) => d.isNone && !ordinaryAssessment g p) then
    ["transfer duty: potential s.32A premium assessment needs execution date; event-date fallback retained (B)"] else [])
  ++ (if g.purchases.any (fun p => duty.kinds.contains p.kind || dutyHome.kinds.contains p.kind) then
    ["published transfer-duty calculation uses nearest whole-AUD output; global currency fields do not carry full cent amounts"] else [])
  ++ valuationNotes g
  ++ aggNotes g

-- 2026/27 bases: $225 at 18 000, $525 at 38 000, $11,602.50 at 387 000 (Revenue NSW)
#guard duty26.amount { kind := .land, price := 18000 } == 225
#guard duty26.amount { kind := .land, price := 38000 } == 525
-- a home of $1,000,100: 2026/27 $39,192 (2025-26 $39,417)
#guard dutyHome26.amount { kind := .home, price := 1000100 } == 39192
#guard dutyHome25.amount { kind := .home, price := 1000100 } == 39417
-- premium band above $3,870,000: $194,137.50 + 7 % of 130 050
#guard dutyHome26.amount { kind := .home, price := 4000050 } == 203241
#guard dutyHomeFH26.amount { kind := .home, price := 800000, firstHome := true } == 0

/-- Duty booked on dated transactions (guards). -/
def at0 (ts : List (Purchase × Option Nat)) : List (Purchase × Nat) := ts.map fun (p, d) => (p, d.getD 0)
def dueOn26 (ts : List (Purchase × Nat)) : Int := isum ((dutyOn26 ts).map (·.due))
def splitEq26 (k : AssetKind) (v : Int) (d : Nat) : Bool :=
  dueOn26 ((txnsOf [({ kind := k, price := v / 2 }, some d, "x"), ({ kind := k, price := v - v / 2 }, some d, "x")]).map fun (p, e) => (p, e.getD d))
    == dueOn26 [(up100 { kind := k, price := v }, d)]
-- s. 25: both sides of every 2026-27 threshold, and of the 2025-26 ones before 1 July 2026, and of both premium thresholds
#guard [18000, 38000, 103000, 387000, 1290000].all fun t => splitEq26 .land t 20260801 && splitEq26 .land (t + 100) 20260801
#guard [17000, 37000, 99000, 372000, 1240000].all fun t => splitEq26 .land t 20260301 && splitEq26 .land (t + 100) 20260301
#guard splitEq26 .home 3870000 20260801 && splitEq26 .home 3870100 20260801 && splitEq26 .home 3721000 20260301 && splitEq26 .home 3721100 20260301
-- theory 2026 case: A$10,867,400 home as two halves on 1.7.2026: one arrangement 683,955; separate purchases 2 x 303,596
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 5433700 }, some 20260701, "a"), ({ kind := .home, price := 5433700 }, some 20260701, "a")])) == 683955
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 5433700 }, some 20260701, ""), ({ kind := .home, price := 5433700 }, some 20260701, "")])) == 607192
-- s. 25 (4A): parts dated 10.7.2026 and 20.6.2026 take the 2025-26 thresholds; both after 1.7.2026 the 2026-27 ones
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 500100 }, some 20260710, "a"), ({ kind := .home, price := 500000 }, some 20260620, "a")])) == 39417
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 500100 }, some 20260710, "a"), ({ kind := .home, price := 500000 }, some 20260720, "a")])) == 39192
-- s. 78A (1) on the aggregate value
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a"), ({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a")])) == 0
#guard dueOn26 (at0 (txnsOf [({ kind := .home, price := 400000, firstHome := true }, some 20260801, "a"), ({ kind := .home, price := 400100, firstHome := true }, some 20260801, "a")])) == dutyHome26.amount { kind := .home, price := 800100 }

end AuGlobal.Y2026.Duty
