import R4Common
import TaxKernel.Global2

/-! # Mali: the two contributions of Ordonnance n° 2025-007/PT-RM du 7 février 2025 (2025 fix ML 2025-FIX-1)

erratum 'ml pit, 1, 2, 4 (2025-model gaps)' (JO 2025-03 pp. 90-91, research/src/ml/r7/jo/mali-jo-2025-03.full.txt):

* chapter I, arts. 1-9: the **Contribution spéciale de Solidarité** (CSS), "assise sur le chiffre d'affaires hors taxe
  réalisé par les entreprises relevant de l'impôt sur les bénéfices industriels et commerciaux ou de l'impôt sur les
  sociétés" (art. 2), "Le taux ... est fixé à 0,5%" (art. 4); chargeable as VAT is (art. 5), so on the turnover from
  7.2.2025: an annual turnover is taken evenly over the year (328/365 of 2025); art. 6 makes it deductible for IBIC/IS:
  the profit input is profit before tax per the accounts, so it is taken as already net of the CSS (as for the patente);
* chapter II, arts. 10-17: the **Contribution spéciale sur la consommation des boissons alcoolisées**, "à la charge du
  consommateur" (art. 11), base "le volume en litres" (art. 16), art. 17 tariffs: local drinks above 6° up to 15°
  1 000 F CFA per litre, above 15° 3 000; imported (HS 2203, 2204, 2205, 2208) above 6° up to 15° 2 000, above 15°
  6 000. Drinks of 6° or less pay nothing. The kernel's ExciseRule reads the litres, strength and origin of each
  basket line (`imported`, else local) and takes 328/365 of an undated 2025 line.

Neither is in the CGI; the ordinance (published in the JO of 7.2.2025) sets no other date. No 2025-26 act amends it
('s complete JO 2025-26 screen). Both apply in full from 2026 (`cssDays`, `validFrom`), none before 2025. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- The ordinance's date: signature and JO issue of 7.2.2025. -/
def ord2025_007 : String := "2025-02-07"

/-- Days of `year` on which the CSS is due: 0 before 2025, 328 in 2025, the whole year from 2026. -/
def cssDays (year : Nat) : Nat := daysInYear year - startDay year ord2025_007

#guard cssDays 2024 == 0
#guard cssDays 2025 == 328
#guard cssDays 2026 == 365

def cssName : String := "Contribution spéciale de Solidarité (0,5 % of turnover excluding tax)"

def cssStatute : String :=
  "Ordonnance n° 2025-007/PT-RM du 7.2.2025 (JO 2025-03 pp. 90-91) arts. 1-5: 0,5 % of the turnover excluding tax of every enterprise liable to IBIC or IS, from 7.2.2025; art. 6: deductible for IBIC/IS (the profit input is taken as after it, as for the patente)"

/-- 0,5 % of the year's turnover from 7.2.2025 (an annual turnover spread evenly over the year). -/
def cssCharges (year : Nat) (co : Company) : List Charge :=
  let d := cssDays year
  let n := daysInYear year
  if d == 0 || co.turnover ≤ 0 then [] else
  [charge .salesTax cssName co.turnover (fun b => scaleDays b d n) (fun b => divR .down (b * 50) 10000)
    (statute := cssStatute ++ (if d == n then "" else s!"; {d}/{n} of the year's turnover"))]

def css : Family :=
  { name := "5112 Contribution spéciale de Solidarité", covers := [.salesTax],
    run := fun _ g _ => if g.entity != .company then [] else cssCharges g.year g.company }

def cssT (y : Nat) : CanonGlobal :=
  { id := "c", year := y, entity := .company, household := { id := "c" },
    company := { turnover := 365000000, profit := 10000000 } }
#guard (css.run [] (cssT 2025) []).map (·.due) == [1640000]
#guard (css.run [] (cssT 2026) []).map (·.due) == [1825000]
#guard (css.run [] (cssT 2024) []).map (·.due) == []
#guard (css.run [] { cssT 2025 with entity := .household } []).map (·.due) == []

def alcName : String := "Contribution spéciale sur la consommation des boissons alcoolisées"

def alcStatute (s : String) : String :=
  "Ordonnance n° 2025-007/PT-RM du 7.2.2025 (JO 2025-03 p. 91) arts. 10-17, from 7.2.2025: " ++ s

def alcRules : List ExciseRule :=
  [Good.beer, Good.wine, Good.spirits].flatMap fun gd =>
    [{ good := gd, name := alcName, perUnitNum := 1000, minAbvBp := 600, maxAbvBp := 1500, imported := some false,
       validFrom := ord2025_007, statute := alcStatute "local drinks above 6° up to 15°, 1 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 3000, minAbvBp := 1500, imported := some false,
       validFrom := ord2025_007, statute := alcStatute "local drinks above 15°, 3 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 2000, minAbvBp := 600, maxAbvBp := 1500, imported := some true,
       validFrom := ord2025_007, statute := alcStatute "imported drinks (HS 2203, 2204, 2205, 2208) above 6° up to 15°, 2 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 6000, minAbvBp := 1500, imported := some true,
       validFrom := ord2025_007, statute := alcStatute "imported drinks above 15°, 6 000 F CFA per litre" }]

def alcohol : Family := exciseRuleFamily alcName alcRules

/-- Basket lines of alcoholic drinks with no litres or no strength: the per-litre contribution cannot be computed. -/
def alcNotes (g : CanonGlobal) : List String :=
  if cssDays g.year == 0 then [] else
  if g.consumption.any (fun s => [Good.beer, Good.wine, Good.spirits].contains s.good && (s.quantity ≤ 0 || s.abvBp ≤ 0)) then
    [alcName ++ " (Ord. 2025-007 arts. 16-17: per litre by strength and origin): basket lines of beer, wine or spirits without quantity or abvBp are not computed"]
  else []

def alcT (y : Nat) : CanonGlobal :=
  { id := "h", year := y, household := { id := "h" },
    consumption := [{ good := .spirits, amount := 100000, quantity := 10000, abvBp := 4000 },
                    { good := .beer, amount := 50000, quantity := 50000, abvBp := 500 },
                    { good := .wine, amount := 30000, quantity := 3650, abvBp := 1200 },
                    { good := .beer, amount := 20000, quantity := 10000, abvBp := 800 }],
    raw := (Lean.Json.parse "{\"consumption\": [{\"good\": \"spirits\", \"imported\": true}, {\"good\": \"beer\"}, {\"good\": \"wine\"}, {\"good\": \"beer\"}]}").toOption.getD Lean.Json.null }
-- 2026: imported spirits 10 l x 6 000; beer 5 % vol pays nothing; local wine 3,65 l x 1 000; local beer 8 % 10 l x 1 000
#guard (alcohol.run [] (alcT 2026) []).map (·.due) == [60000, 3650, 10000]
-- 2025: 328/365 of each undated annual line
#guard (alcohol.run [] (alcT 2025) []).map (·.due) == [53916, 3280, 8986]
#guard (alcohol.run [] (alcT 2024) []).map (·.due) == []
#guard alcNotes (alcT 2025) == []
#guard (alcNotes { alcT 2025 with consumption := [{ good := .beer, amount := 1000 }] }).length == 1
#guard alcNotes { alcT 2024 with consumption := [{ good := .beer, amount := 1000 }] } == []

end MlGlobal
