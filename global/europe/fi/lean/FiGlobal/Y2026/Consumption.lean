import FiGlobal.Consumption

/-!
# FI 2026: arvonlisävero (5111) (y2026 S3)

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

alcohol excise from 1.1.2026, laki alkoholi- ja alkoholijuomaverosta 1471/1994 liite
as replaced by 1051/2025 (1099/2025 from 1.4.2026 keeps these groups): 12 beer over 3,5 % 36,71 snt/cl ethyl alcohol;
24 wine over 8 to 15 % 504,97 snt/l; 43 ethyl alcohol over 10 % 56,28 snt/cl (A). Tupakkavero (laki 1470/1994 liite as
replaced by 1353/2025): table C 1.1.-30.6.2026 cigarettes 11,05 snt/kpl + 52,0 %, minimum 40,76 snt/kpl; table D
1.7.-31.12.2026 11,59 snt/kpl + 52,0 %, minimum 42,56 snt/kpl (A). The minimum is written as in the 2025 rules
(minNum / 100 000, as read there). Fuel, electricity and other tobacco stay incomplete.
-/

namespace FiGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global FiGlobal.Consumption

def vat26 : Vat := { vat with reduced := 1350 }

def vatStatute26 : String := "Arvonlisäverolaki (1501/1993) 84 § (25,5 %), 85 § (13,5 %, L 1358/2025, effective 1.1.2026), 85 a § (10 %), 3 § (20 000 euroa)"

def excise26 : Excise :=
  { rates := [
      { good := .beer, name := "Excise duty on beer", perUnitNum := 3671, perUnitDen := 100, onPureAlcohol := true, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 12: 36,71 snt/cl etyylialkoholia (2026)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 50497, perUnitDen := 10000, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 24: 504,97 snt/l (2026)" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 1407, perUnitDen := 25, onPureAlcohol := true, statute := "Laki 1471/1994 liite (1051/2025, 1099/2025), tuoteryhmä 43: 56,28 snt/cl etyylialkoholia (2026)" }] }

def gx26C : ExciseRule :=
  { gxDated0 with perUnitNum := 1105, minNum := 4076, validFrom := "2026-01-01", validTo := "2026-07-01", statute := "Laki tupakkaverosta 1470/1994 liite (1353/2025), verotaulukko C (1.1.-30.6.2026): savukkeet 11,05 snt/kpl + 52,0 %, vähimmäisvero 40,76 snt/kpl" }
def gx26D : ExciseRule :=
  { gxDated1 with perUnitNum := 1159, minNum := 4256, validFrom := "2026-07-01", validTo := "2027-01-01", statute := "Laki tupakkaverosta 1470/1994 liite (1353/2025), verotaulukko D (1.7.-31.12.2026): savukkeet 11,59 snt/kpl + 52,0 %, vähimmäisvero 42,56 snt/kpl" }
def gx26Rules : List ExciseRule := [gx26C, gx26D]
/-- Vero current2026 tableC/D:11.05/11.59cents perstick+52%,min40.76/42.56cents.
The exact annual numerator is weighted181/184days; no intermediate wholeEUR conversion. -/
def cigaretteNumerator26 (s : Spend) (secondHalf : Bool) : Int :=
  max (pos s.quantity * (if secondHalf then 1159 else 1105) + pos s.amount * 5200000)
    (pos s.quantity * (if secondHalf then 4256 else 4076))
def cigaretteDue26 (s : Spend) (x : SpendX) : Int :=
  match dayOfYear? 2026 x.date with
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
       ++ excise26.charges g.consumption
       ++ cigaretteCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food || s.good == .nonAlcoholic) then ["alcoholic drinks and tobacco excluded from the 13,5 % food item (85 § 2 mom.): the household's alcohol is in the excise goods"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 FI liquid fuel excise (laki 1472/1994): 2026 not modelled (incomplete)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 FI: excise on electricity, natural gas and tobacco other than cigarettes: 2026 not modelled (incomplete)"] else [])

-- food 11 350 gross: 1 350 VAT in 2026 (2025: 11 400 gross -> 1 400)
#guard vat26.embedded { good := .food, amount := 11350 } == 1350
#guard vat.embedded { good := .food, amount := 11400 } == 1400
#guard vat26.embedded { good := .restaurants, amount := 11350 } == 1350
#guard vat26.embedded { good := .newspapers, amount := 110 } == 10
#guard vat26.embedded { good := .clothing, amount := 12550 } == 2550

-- alcohol 2026: beer 1 000 l at 10 % = 100 l a.a. x 36,71 = 3 671 (2025: 3 620); wine 10 000 l x 5,0497 = 50 497
-- (2025: 45 600); spirits 100 l at 50 % = 50 l x 56,28 = 2 814 (2025: 2 775)
#guard excise26.duty { good := .beer, amount := 3000, quantity := 1000000, abvBp := 1000 } == 3671
#guard excise.duty { good := .beer, amount := 3000, quantity := 1000000, abvBp := 1000 } == 3620
#guard excise26.duty { good := .wine, amount := 8000, quantity := 10000000, abvBp := 1200 } == 50497
#guard excise.duty { good := .wine, amount := 8000, quantity := 10000000, abvBp := 1200 } == 45600
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 5000 } == 2814
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 5000 } == 2775
-- cigarettes 1 000 at 5 000: C 110,5 + 2 600 = 2 710; D 115,9 + 2 600 = 2 715 (2025 B: 2 705); the two windows cover 2026
#guard gx26C.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2710
#guard gx26D.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2715
#guard gxDated1.dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 2705
#guard gx26C.windowDays 2026 + gx26D.windowDays 2026 == 365

end FiGlobal.Y2026.Consumption
