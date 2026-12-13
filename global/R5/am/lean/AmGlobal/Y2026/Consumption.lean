import AmGlobal.Consumption

/-!
# Armenia 2026: 5111 ԱԱՀ and 5121 ակցիզային հարկ

Source: `y2026/research/am.json` (armenia-law, Tax Code ՀՕ-165-Ն, arlis 109017, versions in force 2025-07-01 and
2026-11-22).
* **Art. 63 (1)** (20 %) identical; art. 59 (2.1) catering regime repealed and art. 64 (2) 1) reworded (not in the
  model's classes): VAT unchanged.
* **Art. 88 (1)** column "from 1 January 2026" (scheduled since ՀՕ-517-Ն of 07.12.22): row 2 spirits 4 600 AMD per
  litre (2025: 4 200), row 10 tobacco 19 500 per 1 000 (17 700); **art. 88 (2)** coefficient 1.24 for 2026 (1.16) on
  rows 6, 7, 17, 18 (beer 150, wine 165, petrol 43 600, diesel 14 200). The art. 88 (3) strength increment for
  spirits is kept as in 2025 (not re-read; grade B for spirits).
-/

namespace AmGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common AmGlobal

-- Y2026: art. 88 (2) coefficient for 2026: 1.24
def coef2026 : Int := 124

-- Y2026: art. 88 (1) row 2, 2026 column: 4 600 AMD per litre (+ the art. 88 (3) increment, as 2025)
def spiritsDuty26 (s : Spend) : Int :=
  let extraTenths : Int := if s.abvBp > 4000 then 75 * ((s.abvBp - 4000) / 100) else 0
  divR .down (s.quantity * (46000 + extraTenths)) 10000

def ratePerLitre26 (g : Good) : Option (Int × Int × String) :=
  match g with
  | .beer => some (150 * coef2026, 100, "art. 88(1) row 6 (150 per litre) × art. 88(2) 1.24 (2026)")
  | .wine => some (165 * coef2026, 100, "art. 88(1) row 7 (165 per litre) × art. 88(2) 1.24 (2026)")
  -- Y2026: art. 88 (1) row 10, 2026 column: 19 500 per 1 000 sticks
  | .cigarettes => some (19500, 1000, "art. 88(1) row 10 (19 500 per 1 000 sticks from 1.1.2026, not × coefficient)")
  | _ => none

def exciseDuty26 (s : Spend) : Option (Int × String) :=
  if s.good == .spirits then some (spiritsDuty26 s, "art. 88(1) row 2 (4 600 per litre from 1.1.2026), art. 88(3)")
  else match ratePerLitre26 s.good with
    | some (n, d, st) => some (divR .down (s.quantity * n) (d * 1000), st)
    | none => none

def fuel26 : List ExciseRule :=
  [{ good := .petrol, name := "Ակցիզային հարկ", perKgNum := 43600 * coef2026, perKgDen := 100 * 1000,
     statute := "Tax Code art. 88(1) row 17 (43 600 per tonne) × art. 88(2) 1.24 (2026)" },
   { good := .diesel, name := "Ակցիզային հարկ", perKgNum := 14200 * coef2026, perKgDen := 100 * 1000,
     statute := "Tax Code art. 88(1) row 18 (14 200 per tonne) × art. 88(2) 1.24 (2026)" }]

def consumption26 : Family :=
  { name := "5111 ԱԱՀ, 5121 ակցիզային հարկ", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [aah.basketCharge g.consumption "Tax Code art. 63(1) (20 %), art. 64(2) 1)-5), 11), 24), 44), 47); 2026: unchanged"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [aah.businessCharge g.company "Tax Code art. 59(4) (115 M threshold), art. 63; 2026: unchanged"] else [])
      ++ (g.consumption.filterMap fun s => (exciseDuty26 s).map fun (d, st) =>
            exciseCharge "Ակցիզային հարկ" s d s!"Tax Code {st}")
      ++ exciseRuleCharges fuel26 g }

def consumptionFamilies : List Family := [consumption26]

-- 1 litre of spirits at 40 %: 4 600 (2025: 4 200); 1 000 cigarettes: 19 500 (17 700); 1 litre of beer: 186 (174)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard spiritsDuty26 { good := .spirits, amount := 9000, quantity := 1000, abvBp := 4000 } == 4600
#guard spiritsDuty { good := .spirits, amount := 9000, quantity := 1000, abvBp := 4000 } == 4200
#guard (exciseDuty26 { good := .cigarettes, amount := 30000, quantity := 1000000 }).map (·.1) == some 19500
#guard (exciseDuty26 { good := .beer, amount := 600, quantity := 1000 }).map (·.1) == some 186
#guard (exciseDuty { good := .beer, amount := 600, quantity := 1000 }).map (·.1) == some 174

end AmGlobal.Y2026

-- B6 statute tests: begin (drams, 2026; expected values by arithmetic from the anchored coefficient (AmGlobal/Anchors.lean) and Tax Code art. 88; not the model's output)
section B6Excise
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Tax Code art. 88 (1) rows 6, 7 (beer 150, wine 165 a litre) x art. 88 (2) coefficient 1,24 for 2026: 186 and 204,6 a litre.
   10 litres of wine: 2 046; 10 litres of beer: 1 860. -/
-- provenance: statute (Tax Code art. 88 (1) rows 6-7, art. 88 (2) 1,24 (2026), via anchor anchor_AmGlobal_Y2026_coef2026)
#guard (AmGlobal.Y2026.ratePerLitre26 .wine).map (·.1) == some 20460
#guard (AmGlobal.Y2026.exciseDuty26 { good := .wine, amount := 50000, quantity := 10000 }).map (·.1) == some 2046
#guard (AmGlobal.Y2026.exciseDuty26 { good := .beer, amount := 50000, quantity := 10000 }).map (·.1) == some 1860
/- art. 88 (1) rows 17, 18 (petrol 43 600, diesel 14 200 a tonne) x 1,24: 54 064 and 17 608 a tonne.
   one tonne (1 000 000 g) of each: 54 064; 17 608. -/
-- provenance: statute (Tax Code art. 88 (1) rows 17-18, art. 88 (2) 1,24 (2026), via anchors anchor_AmGlobal_Y2026_coef2026 / anchor_AmGlobal_Y2026_fuel26)
#guard (TaxKernel.Global.exciseRuleCharges AmGlobal.Y2026.fuel26 (b6g "{\"id\":\"a\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":600000,\"massG\":1000000},{\"good\":\"diesel\",\"amount\":600000,\"massG\":1000000}]}")).map (·.due) == [54064, 17608]
end B6Excise
-- B6 statute tests: end
