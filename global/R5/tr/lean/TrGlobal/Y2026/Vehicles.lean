import TrGlobal.Vehicles

/-!
# Türkiye 2026: motorlu taşıtlar vergisi (MTV, 5200) on cars, motorcycles, minibuses and buses

**Cumhurbaşkanı Kararı 10783** (RG 31.12.2025, 5. mükerrer, `resmigazete.gov.tr/eskiler/2025/12/20251231M5-23.pdf`)
art. 1: "2026 yılı motorlu taşıtlar vergisi tutarlarının tespitinde uygulanmak üzere %18,95 (on sekiz virgül doksan beş)
olarak belirlenmiştir"; **MTV Genel Tebliği Seri No. 58** art. 3-4 (same Gazette) quotes Law 197 art. 10: the 2026
amounts of the (I) and (I/A) tariffs are the 2025 amounts increased by 18,95 %, fractions of 1 TL dropped, and the (I)
tariff's value bands increased by the same rate, fractions of 100 TL dropped; the Tebliğ prints the tables (images, OCR
by research F at 600 dpi: 96 of the 135 predicted amounts and 6 of 7 value bands appear verbatim, none contradicted; A).
The 2026 rules are the 2025 rules (`TrGlobal.mtv`, Tebliğ Seri 57), including tariff (II) minibuses/buses, with that revaluation applied to every amount and to
every finite `value` bound; engine and power bounds, ages and the electric 25 % multiplier are unchanged. Age counts from
the line's tax year, so a 2026 line ages every car by one year. Builder 3. -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Law 197 art. 10 with CK 10783: amount x 1,1895, fractions of 1 TL dropped. -/
def revalAmount (x : Int) : Int := x * 11895 / 10000
/-- Value bands x 1,1895, fractions of 100 TL dropped; open bounds (−1, 10^12) kept. -/
def revalValue (x : Int) : Int := if x ≤ 0 ∨ x ≥ 1000000000000 then x else x * 11895 / 10000 / 100 * 100

def revalTable (q : QtyTable) : QtyTable := { q with bands := q.bands.map fun (f, a) => (f, revalAmount a) }

def reval26 (t : VehicleTax) : VehicleTax :=
  { t with
    fixed := revalAmount t.fixed,
    parts := t.parts.map fun (a, q) => (a, revalTable q),
    «when» := t.«when».map fun (a, lo, hi) =>
      if a == VehicleAttr.value then (a, revalValue lo, revalValue hi) else (a, lo, hi),
    statute := t.statute ++ "; 2026: x 1,1895, fractions dropped (Law 197 art. 10; CK 10783 art. 1; MTV Genel Tebliği Seri 58, RG 31.12.2025 5. mük.)" }

def mtv26 : List VehicleTax := TrGlobal.mtv.map reval26

def vehicles26 : Family := TrGlobal.mtvConfirmedFamily mtv26

def vehicleFamilies26 : List Family := [vehicles26]

def vehiclesNotes26 (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then [] else if !TrGlobal.mtvFactsReady g then
    ["MTV 2026: registered owner, fuel class, driver-inclusive seat count for minibuses/buses, no Art. 4 exemption, model year equal to first-registration year, initial car tax value and full-year liability not all confirmed; not computed (Law 197 arts. 2-5, 7-9)"]
  else
    vehicleTaxUnknown "motorlu taşıtlar vergisi" mtv26 g ++ vehicleTaxUnmatched "motorlu taşıtlar vergisi" mtv26 g ++
      ["MTV 2026: 2025 tables x 1,1895 (CK 10783, MTV Genel Tebliği Seri 58); confirmed model year equals first-registration year; (I) tariff value is the confirmed initial taxable value; full-year liability; only-electric cars and motorcycles at 25 % of the applicable row; (II) tariff minibuses/buses computed by stated seat class and fuel; other (II)/(IV) classes not computed"]

/-! GİB MTV General Communiqué Serial 58 art. 4(2), 2026 tariff (II),
https://www.resmigazete.gov.tr/eskiler/2025/12/20251231M5-23.pdf
SHA-256 060643c042a351d78f6710344760efd7c175a88767043d2255e2465149159b72, page 3:
“1) Minibüs” 6.875 / 4.540 / 2.214 TL; “3) Otobüs ... 25 kişiye kadar”
17.370 / 10.372 / 4.540 TL; “26-35 kişiye kadar” 20.831 / 17.370 / 6.875 TL;
“36-45 kişiye kadar” 23.182 / 19.662 / 9.167 TL; “46 kişi ve yukarısı”
27.811 / 23.182 / 13.876 TL, by ages 1–6 / 7–15 / 16+. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ([5780,3817,1862,14603,8720,3817,17513,14603,5780,19489,16530,7707,23381,19489,11666] : List Int).map revalAmount ==
  [6875,4540,2214,17370,10372,4540,20831,17370,6875,23182,19662,9167,27811,23182,13876]

/- Research F's printed row (<= 1300 cm³, value <= 309.100 TL): 5 750 / 4 010 / 2 238 / 1 689 by age; 2025: 4 834 ... -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (revalTable (QtyTable.ofCeilings [(2, 4834), (5, 3372), (10, 1882), (14, 1420)] 499)).amount 0 == 5750
#guard (revalTable (QtyTable.ofCeilings [(2, 4834), (5, 3372), (10, 1882), (14, 1420)] 499)).amount 3 == 4010
#guard (revalTable (QtyTable.ofCeilings [(2, 4834), (5, 3372), (10, 1882), (14, 1420)] 499)).amount 7 == 2238
#guard (revalTable (QtyTable.ofCeilings [(2, 4834), (5, 3372), (10, 1882), (14, 1420)] 499)).amount 12 == 1689
#guard (QtyTable.ofCeilings [(2, 4834), (5, 3372), (10, 1882), (14, 1420)] 499).amount 0 == 4834
/- The printed 2026 value bands: 309.100 / 541.500 / 775.100 / 968.100 / 1.937.500 / 3.683.200 TL. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [259900, 455300, 651700, 813900, 1628900, 3096500].map revalValue == [309100, 541500, 775100, 968100, 1937500, 3683200]
#guard revalValue 1000000000000 == 1000000000000 && revalValue (-1) == -1
#guard mtv26.length == TrGlobal.mtv.length
#guard (mtv26.head?.map (·.multiplierBp)) == (TrGlobal.mtv.head?.map (·.multiplierBp))
#guard vehicles26.name == TrGlobal.vehicles.name

end TrGlobal.Y2026
