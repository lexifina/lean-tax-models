import R4Common
import TaxKernel.Global2

/-! # Mali: the impôt spécial sur certains produits (ISCP) at the rates of Décret n° 2025-0732/PT-RM du 29.10.2025
(2025 fix ML 2025-FIX-2)

(errata and progress row ML 1, after's note-only ML 2025-FIX-1): the decree, published in the
Journal officiel 2025-31 bis of 21.11.2025 (pp. 1350-1353, research/src/ml/r7/jo/mali-jo-2025-31-bis.full.txt), sets
"les taux de l'Impôt spécial sur certains Produits (ISCP) applicables aux Produits visés à l'article 240 (nouveau) et
l'article 240 A du Code général des Impôts ... tels qu'ils figurent en annexe" (art. 1er), "La base taxable de l'ISCP est
le chiffre d'affaires hors taxes" (art. 2), and abrogates Décret 2022-0555 (art. 3). It states no other commencement
than its date: it applies from 29.10.2025 (R8: "In force from the decree (29.10.2025; abrogates decree 2022-0555)").
Annex rates on the model's basket goods: beers (22.03), wines (22.04), vermouths (22.05), other fermented drinks (22.06),
spirits (22.07-22.08) 50 %; cigars, cigarillos, cigarettes and other tobacco 45 % (cigarettes of range 3: 30 %, not
separable: 45 % taken); sweetened or flavoured waters 10 % (energy drinks 15 % and juices 12 % not separable from the
non-alcoholic line: 10 % taken). Base: the value before the ISCP and VAT (18 %): the kernel ExciseRule `.beforeTax`.
1.1-28.10.2025 (Décret 2022-0555 rates, not read) is not modelled: an undated 2025 line pays 64/365 of the year. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- The decree's date (signature; JO of 21.11.2025). -/
def dec2025_0732 : String := "2025-10-29"

def iscpName : String := "Impôt spécial sur certains produits (ISCP)"

def iscpStatute (s : String) : String :=
  "CGI art. 240 (nouveau) and Décret n° 2025-0732/PT-RM du 29.10.2025 (JO 2025-31 bis) art. 1er and annex, art. 2 (base: turnover excluding taxes), from 29.10.2025: " ++ s

def iscpRule (gd : Good) (bp : Int) (s : String) : ExciseRule :=
  { good := gd, name := iscpName, adValoremBp := bp, valueBase := .beforeTax, vatBp := 1800,
    validFrom := dec2025_0732, statute := iscpStatute s }

def iscpRules : List ExciseRule :=
  [iscpRule .beer 5000 "beers (22.03) 50 %", iscpRule .wine 5000 "wines and other fermented drinks (22.04-22.06) 50 %",
   iscpRule .spirits 5000 "spirits (22.07-22.08) 50 %",
   iscpRule .cigarettes 4500 "cigarettes 45 % (range 3: 30 %, not separable)",
   iscpRule .tobaccoOther 4500 "cigars, cigarillos and other tobacco 45 %",
   iscpRule .nonAlcoholic 1000 "sweetened or flavoured waters 10 % (energy drinks 15 %, juices 12 %: not separable)"]

/-- Official JO2025-31bis21Nov2025 pp1350-1353, Decree2025-0732 arts1-2/annex; alcohol50%, explicitcigarette ranges1/2 45%,range3 30%, turnoverexcludingtaxes. New declaredbase route restricted to December2025 afterpublication; prior date interpretation unchanged. https://sgg-mali.ml/ Caller supplies the complete legal base and stated classification. -/
def declaredDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2025 || s.amount < 0 || s.quantity < 0 then none else
  if x.date < "2025-12-01" || x.date > "2025-12-31" then none else
  if (s.good == .beer || s.good == .wine || s.good == .spirits) && x.sub == "statutoryExciseValue" then
    some (divR .down (s.amount * 50) 100)
  else if s.good == .cigarettes && (x.sub == "range12StatutoryValue" || x.sub == "range3StatutoryValue") then
    some (divR .down (s.amount * (if x.sub == "range3StatutoryValue" then 30 else 45)) 100)
  else none

def declaredCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty2025 g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := "Official JO2025-31bis21Nov2025 pp1350-1353, Decree2025-0732 arts1-2/annex; alcohol50%, explicitcigarette ranges1/2 45%,range3 30%, turnoverexcludingtaxes. New declaredbase route restricted to December2025 afterpublication; prior date interpretation unchanged. https://sgg-mali.ml/")]
    | none => (iscpRules.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def iscp : Family :=
  { (exciseRuleFamily iscpName iscpRules) with run := fun _ g _ => declaredCharges2025 g }

/-- What the ISCP family does not compute. -/
def iscpNotes (g : CanonGlobal) : List String :=
  let gs := [Good.beer, Good.wine, Good.spirits, Good.cigarettes, Good.tobaccoOther, Good.nonAlcoholic]
  if !(g.consumption.any fun s => gs.contains s.good) then [] else
  (if g.year == 2025 then [iscpName ++ " from 1.1 to 28.10.2025 (Décret 2022-0555 rates, not read): not modelled; an undated 2025 line pays the decree 2025-0732 rates on 64/365 of it"] else []) ++
  (if g.consumption.any (fun s => s.good == .cigarettes) then [iscpName ++ ": cigarettes of range 3 (30 %) are not separable: 45 % applied"] else []) ++
  (if g.consumption.any (fun s => s.good == .nonAlcoholic) then [iscpName ++ ": energy drinks (15 %) and fruit or vegetable juices (12 %) are not separable from the non-alcoholic line: 10 % (sweetened waters) applied"] else []) ++
  ["the ISCP on coffee (10 %), kola nuts (20 %), cosmetics (10 %), plastic bags (10 %) and other annex products is not modelled (no basket line)"]

-- 11 800 F paid (VAT 18 % incl.): net 10 000; spirits value 10 000 / 1,5 = 6 666, 50 % = 3 333;
-- cigarettes 10 000 / 1,45 = 6 896, 45 % = 3 103; sweetened drink 10 000 / 1,1 = 9 090, 10 % = 909
#guard (iscpRule .spirits 5000 "").dutyOn { good := .spirits, amount := 11800, quantity := 1000 } {} == 3333
#guard (iscpRule .cigarettes 4500 "").dutyOn { good := .cigarettes, amount := 11800, quantity := 1000 } {} == 3103
#guard (iscpRule .nonAlcoholic 1000 "").dutyOn { good := .nonAlcoholic, amount := 11800, quantity := 1000 } {} == 909
-- the window: 64 days of 2025 (29.10-31.12), all of 2026, none of 2024
#guard (iscpRule .beer 5000 "").windowDays 2025 == 64
#guard (iscpRule .beer 5000 "").windowDays 2026 == 365
#guard (iscpRule .beer 5000 "").windowDays 2024 == 0

def iscpT (y : Nat) : CanonGlobal :=
  { id := "h", year := y, household := { id := "h" },
    consumption := [{ good := .spirits, amount := 11800, quantity := 1000, abvBp := 4000 },
                    { good := .food, amount := 11800 }] }
#guard (iscp.run [] (iscpT 2026) []).map (·.due) == [3333]
#guard (iscp.run [] (iscpT 2024) []).map (·.due) == []
#guard ((iscp.run [] (iscpT 2025) []).map (·.due)).length == 1
#guard (iscpNotes (iscpT 2025)).length == 2
#guard (iscpNotes (iscpT 2026)).length == 1
#guard iscpNotes { iscpT 2025 with consumption := [{ good := .food, amount := 100 }] } == []

end MlGlobal
