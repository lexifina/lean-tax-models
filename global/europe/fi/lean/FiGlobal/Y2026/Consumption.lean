import FiGlobal.Consumption
import TaxKernel.WellFormed

/-!
# FI 2026: arvonlisävero (5111) (builder 2, y2026 S3)

Source: official Finlex, national Finland, AVL1501/1993section85intro as amended
by Act1358/2025 (22December2025), effective1January2026. Operative words:
"Seuraavien palvelujen myynnistä sekä seuraavien tavaroiden myynnistä,
yhteisöhankinnasta, siirrosta varastointimenettelystä ja maahantuonnista
suoritettava vero on 13,5 prosenttia veron perusteesta".
https://www.finlex.fi/fi/lainsaadanto/1993/1501, held alvl_new.html raw SHA256
6f936617d10e451dbdab8a9e5724d3b067d7126d9d76cd60a7751db89bcf2e08.
The normative note says "L:lla 1358/2025 muutettu johdantokappale tuli voimaan
1.1.2026". Existing goods mapping and2025/2026 rates are retained; this update
records the authority and start date, without expanding the provision's scope.

Builder 5 (errata reviewer L fi 2, 3): alcohol excise from 1.1.2026, laki alkoholi- ja alkoholijuomaverosta 1471/1994 liite
as replaced by 1051/2025 (1099/2025 from 1.4.2026 keeps these groups): 12 beer over 3,5 % 36,71 snt/cl ethyl alcohol;
24 wine over 8 to 15 % 504,97 snt/l; 43 ethyl alcohol over 10 % 56,28 snt/cl (A). Tupakkavero (laki 1470/1994 liite as
replaced by 1353/2025): table C 1.1.-30.6.2026 cigarettes 11,05 snt/kpl + 52,0 %, minimum 40,76 snt/kpl; table D
1.7.-31.12.2026 11,59 snt/kpl + 52,0 %, minimum 42,56 snt/kpl (A). The minimum is written as in the 2025 rules
(minNum / 100 000, as read there). Fuel, electricity and other tobacco stay grade C.
-/

namespace FiGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global FiGlobal.Consumption

def vat26 : Vat := { vat with reduced := 1350 }

-- provenance: property (well-formedness of the parameter record)
theorem vat26_valid : TaxKernel.Global.Vat.wf vat26 = true := by decide

def vatStatute26 : String := "Arvonlisäverolaki (1501/1993) 84 § (25,5 %), 85 § (13,5 %, L 1358/2025, effective 1.1.2026), 85 a § (10 %), 3 § (20 000 euroa)"

def excise26 : Excise :=
  { rates := [
      { good := .beer, name := "Excise duty on beer", perUnitNum := 3671, perUnitDen := 100, onPureAlcohol := true, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 12: 36,71 snt/cl etyylialkoholia (2026)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 50497, perUnitDen := 10000, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 24: 504,97 snt/l (2026)" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 1407, perUnitDen := 25, onPureAlcohol := true, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 43: 56,28 snt/cl etyylialkoholia (2026)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- Laki alkoholi- ja alkoholijuomaverosta 1471/1994, liite VEROTAULUKKO as replaced by 1051/2025 (in force
1.1.2026, « sovelletaan kalenterivuonna 2026 ») and 1099/2025 (in force 1.4.2026; only group 21 changes, 36,00 ->
50 snt/l). Finlex open data, read 2 Dec 2026. The rate follows the strength band of the product:
« Olut — yli 0,5 mutta enintään 3,5 11. 28,75 senttiä senttilitralta etyylialkoholia — yli 3,5 12. 36,71 »;
« Viinit ja muut käymisteitse valmistetut alkoholijuomat — yli 1,2 mutta enintään 2,8 21. ... — yli 2,8 mutta
enintään 5,5 22. 219,02 senttiä litralta valmista alkoholijuomaa — yli 5,5 mutta enintään 8 23. 340,70 — yli 8
mutta enintään 15 24. 504,97; Viinit — yli 15 mutta enintään 18 25. 504,97 »;
« Etyylialkoholi ... — yli 1,2 mutta enintään 2,8 41. 31,33 senttiä senttilitralta etyylialkoholia — yli 2,8
mutta enintään 10 42. 55,57 — yli 10 43. 56,28; Muut 46. 56,28 ».
A strength not stated (abvBp 0) keeps the main group of the good (12, 24, 43). `aprilOn`: the purchase date is
on or after 1.4.2026 (none: no date, group 21 weighted 90/275 days). -/
def alcoholRate26 (s : Spend) (aprilOn : Option Bool) : Option ExciseRate :=
  let a := s.abvBp
  let perAlcohol (name grp : String) (num : Int) : ExciseRate :=
    { good := s.good, name := name, perUnitNum := num, perUnitDen := 100, onPureAlcohol := true,
      statute := s!"Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä {grp} (2026)" }
  let perLitre (grp : String) (num den : Int) : ExciseRate :=
    { good := s.good, name := "Excise duty on still wine", perUnitNum := num, perUnitDen := den,
      statute := s!"Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä {grp} (2026)" }
  match s.good with
  | .beer =>
    if a != 0 && a ≤ 50 then none
    else if a != 0 && a ≤ 350 then some (perAlcohol "Excise duty on beer" "11: 28,75 snt/cl etyylialkoholia" 2875)
    else some (perAlcohol "Excise duty on beer" "12: 36,71 snt/cl etyylialkoholia" 3671)
  | .wine =>
    if a == 0 then some (perLitre "24: 504,97 snt/l" 50497 10000)
    else if a ≤ 120 then none
    else if a ≤ 280 then
      match aprilOn with
      | some false => some (perLitre "21: 36,00 snt/l (1.1.-31.3.2026)" 3600 10000)
      | some true => some (perLitre "21: 50 snt/l (1.4.2026 alkaen)" 5000 10000)
      | none => some (perLitre "21: 36,00 snt/l 90 päivää, 50 snt/l 275 päivää" (36 * 90 + 50 * 275) 36500)
    else if a ≤ 550 then some (perLitre "22: 219,02 snt/l" 21902 10000)
    else if a ≤ 800 then some (perLitre "23: 340,70 snt/l" 34070 10000)
    else if a ≤ 1800 then some (perLitre "24/25: 504,97 snt/l" 50497 10000)
    else some (perAlcohol "Excise duty on still wine" "46: 56,28 snt/cl etyylialkoholia" 5628)
  | .spirits =>
    if a != 0 && a ≤ 120 then none
    else if a != 0 && a ≤ 280 then some (perAlcohol "Excise duty on ethyl alcohol" "41: 31,33 snt/cl etyylialkoholia" 3133)
    else if a != 0 && a ≤ 1000 then some (perAlcohol "Excise duty on ethyl alcohol" "42: 55,57 snt/cl etyylialkoholia" 5557)
    else some (perAlcohol "Excise duty on ethyl alcohol" "43: 56,28 snt/cl etyylialkoholia" 5628)
  | _ => none

def alcoholCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (s, x) =>
    (alcoholRate26 s ((dayOfYear? 2026 x.date.text).map (fun day => decide (day >= 90)))).map fun e =>
      charge .excise e.name s.quantity id (fun _ => e.duty s) (event := s.good.name) (bearer := .consumer)
        (statute := e.statute)

def gx26C : ExciseRule :=
  { gxDated0 with perUnitNum := 1105, minNum := 4076, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := "Laki tupakkaverosta 1470/1994 liite (1353/2025), verotaulukko C (1.1.-30.6.2026): savukkeet 11,05 snt/kpl + 52,0 %, vähimmäisvero 40,76 snt/kpl" }
def gx26D : ExciseRule :=
  { gxDated1 with perUnitNum := 1159, minNum := 4256, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1), statute := "Laki tupakkaverosta 1470/1994 liite (1353/2025), verotaulukko D (1.7.-31.12.2026): savukkeet 11,59 snt/kpl + 52,0 %, vähimmäisvero 42,56 snt/kpl" }
def gx26Rules : List ExciseRule := [gx26C, gx26D]
/-- Vero current2026 tableC/D:11.05/11.59cents perstick+52%,min40.76/42.56cents.
The exact annual numerator is weighted181/184days; no intermediate wholeEUR conversion. -/
def cigaretteNumerator26 (s : Spend) (secondHalf : Bool) : Int :=
  max (pos s.quantity * (if secondHalf then 1159 else 1105) + pos s.amount * 5200000)
    (pos s.quantity * (if secondHalf then 4256 else 4076))
def cigaretteDue26 (s : Spend) (x : SpendX) : Int :=
  match dayOfYear? 2026 x.date.text with
  | some day => divR .down (cigaretteNumerator26 s (day >= 181)) 10000000
  | none => divR .down (cigaretteNumerator26 s false * 181 + cigaretteNumerator26 s true * 184) (365 * 10000000)
def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, x) =>
    charge .excise "Tupakkavero (savukkeet)" s.quantity id (fun _ => cigaretteDue26 s x)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "Act1470/1994 annex1353/2025; Vero current2026 tableC/D:Jan-Jun11.05c+52%retail min40.76c/stick;Jul-Dec11.59c+52%retail min42.56c; exact dated or annual weighted numerator, read26Nov2026")


set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Arvonlisävero", covers := [.vat, .excise, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat26.basketCharge g.consumption vatStatute26])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat26.businessCharge g.company vatStatute26] else [])
       ++ alcoholCharges26 g
       ++ cigaretteCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food || s.good == .nonAlcoholic) then ["alcoholic drinks and tobacco excluded from the 13,5 % food item (85 § 2 mom.): the household's alcohol is in the excise goods"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 FI liquid fuel excise (laki 1472/1994): 2026 not modelled (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 FI: excise on electricity, natural gas and tobacco other than cigarettes: 2026 not modelled (grade C)"] else [])

-- food 11 350 gross: 1 350 VAT in 2026 (2025: 11 400 gross -> 1 400)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.embedded { good := .food, amount := 11350 } == 1350
#guard vat.embedded { good := .food, amount := 11400 } == 1400
#guard vat26.embedded { good := .restaurants, amount := 11350 } == 1350
#guard vat26.embedded { good := .newspapers, amount := 110 } == 10
#guard vat26.embedded { good := .clothing, amount := 12550 } == 2550

-- alcohol 2026: beer 1 000 l at 10 % = 100 l a.a. x 36,71 = 3 671 (2025: 3 620); wine 10 000 l x 5,0497 = 50 497
-- (2025: 45 600); spirits 100 l at 50 % = 50 l x 56,28 = 2 814 (2025: 2 775)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .beer, amount := 3000, quantity := 1000000, abvBp := 1000 } == 3671
#guard excise.duty { good := .beer, amount := 3000, quantity := 1000000, abvBp := 1000 } == 3620
#guard excise26.duty { good := .wine, amount := 8000, quantity := 10000000, abvBp := 1200 } == 50497
#guard excise.duty { good := .wine, amount := 8000, quantity := 10000000, abvBp := 1200 } == 45600
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 5000 } == 2814
-- strength bands of the 2026 table: beer 1 000 l at 2,8 % (group 11) 805; spirits 1 000 l at 8 % (group 42) 4 445;
-- wine 1 000 l at 5 % (group 22) 2 190; the main groups are unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((alcoholRate26 { good := .beer, amount := 0, quantity := 1000000, abvBp := 280 } none).map (·.duty { good := .beer, amount := 0, quantity := 1000000, abvBp := 280 })) == some 805
#guard ((alcoholRate26 { good := .spirits, amount := 0, quantity := 1000000, abvBp := 800 } none).map (·.duty { good := .spirits, amount := 0, quantity := 1000000, abvBp := 800 })) == some 4445
#guard ((alcoholRate26 { good := .wine, amount := 0, quantity := 1000000, abvBp := 500 } none).map (·.duty { good := .wine, amount := 0, quantity := 1000000, abvBp := 500 })) == some 2190
#guard ((alcoholRate26 { good := .wine, amount := 0, quantity := 10000000, abvBp := 1200 } none).map (·.duty { good := .wine, amount := 0, quantity := 10000000, abvBp := 1200 })) == some 50497
#guard ((alcoholRate26 { good := .beer, amount := 0, quantity := 1000000, abvBp := 1000 } none).map (·.duty { good := .beer, amount := 0, quantity := 1000000, abvBp := 1000 })) == some 3671
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 5000 } == 2775
-- cigarettes 1 000 at 5 000: C 110,5 + 2 600 = 2 710; D 115,9 + 2 600 = 2 715 (2025 B: 2 705); the two windows cover 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gx26C.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2710
#guard gx26D.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2715
#guard gxDated1.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2705
#guard gx26C.windowDays 2026 + gx26D.windowDays 2026 == 365

end FiGlobal.Y2026.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/fin_statute_2025_1051_20261211.txt: "a | Tuoteryhmä | Veron määrä | | | | Olut | | | – yli 0,5 mutta enintään 3,5 | 11. | 28,75 senttiä senttilitralta etyylialkoholia | – yli 3,5 | 12. | 36,71 senttiä senttilitralta etyylialkoholia", quoted; 36.71 senttiä senttilitralta etyylialkoholia (= EUR per litre), beer over 3,5 %): 10,000 l at 5 % vol = 500 l of pure alcohol x 36.71 = 18,355.00
#guard (FiGlobal.Y2026.Consumption.excise26.rates[0]!).specific { good := .beer, amount := 0, quantity := 10000000, abvBp := 500 } == 18355
-- provenance: statute (law/fin_statute_2025_1051_20261211.txt: "alta valmista alkoholijuomaa | – yli 5,5 mutta enintään 8 | 23. | 340,70 senttiä litralta valmista alkoholijuomaa | – yli 8 mutta enintään 15 | 24. | 504,97 senttiä litralta valmista alkoholijuoma", quoted; 504.97 senttiä litralta, wine over 8 up to 15 %): 10,000 litres x 5.0497 = 50,497.0000
#guard (FiGlobal.Y2026.Consumption.excise26.rates[1]!).specific { good := .wine, amount := 0, quantity := 10000000 } == 50497
-- provenance: statute (law/fin_statute_2025_1051_20261211.txt: "| 31,33 senttiä senttilitralta etyylialkoholia | – yli 2,8 mutta enintään 10 | 42. | 55,57 senttiä senttilitralta etyylialkoholia | – yli 10 | 43. | 56,28 senttiä senttilitralta etyylialkoholia", quoted; 56.28 senttiä senttilitralta etyylialkoholia (= EUR per litre), over 10 %): 1,000 l at 40 % vol = 400 l of pure alcohol x 56.28 = 22,512.00
#guard (FiGlobal.Y2026.Consumption.excise26.rates[2]!).specific { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } == 22512
-- B4 excise statute tests: end
