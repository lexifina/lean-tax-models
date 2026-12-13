import MlGlobal.Sub
import R4Common
import TaxKernel.Global2

/-! # Mali: the impôt spécial sur certains produits (ISCP) at the rates of Décret n° 2025-0732/PT-RM du 29.10.2025
(2025 fix ML 2025-FIX-2, builder B9)

Reviewer R8 (errata and progress row ML 1, after builder B8's note-only ML 2025-FIX-1): the decree, published in the
Journal officiel 2025-31 bis of 21.11.2025 (pp. 1350-1353, research/src/ml/r7/jo/mali-jo-2025-31-bis.full.txt), sets
"les taux de l'Impôt spécial sur certains Produits (ISCP) applicables aux Produits visés à l'article 240 (nouveau) et
l'article 240 A du Code général des Impôts ... tels qu'ils figurent en annexe" (art. 1er), "La base taxable de l'ISCP est
le chiffre d'affaires hors taxes" (art. 2), and abrogates Décret 2022-0555 (art. 3). Signature and publication differ; the precise legal changeover for cigarettes is not established here.
Annex rates on the model's basket goods: beers (22.03), wines (22.04), vermouths (22.05), other fermented drinks (22.06),
spirits (22.07-22.08) 50 %; cigars, cigarillos, cigarettes and other tobacco 45 % (cigarettes of range 3: 30 %, not
assessed without the range); non-alcoholic drinks require a classified taxable product and domestic legal base. Base: the value before the ISCP and VAT (18 %): the kernel ExciseRule `.beforeTax`.
Declared domestic bases before 29.10.2025 follow Décret 2022-0555 art. 1er and annex. Unclassified cigarettes are not assessed; ordinary alcohol and other-tobacco retail baskets retain the later 64/365 window in 2025. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- The decree's date (signature; JO of 21.11.2025). -/
-- L057 D5: the day as a typed value (table bound); its text below
def dec2025_0732Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2025 10 29
def dec2025_0732 : String := dec2025_0732Day.iso

def iscpName : String := "Impôt spécial sur certains produits (ISCP)"

def iscpStatute (s : String) : String :=
  "CGI art. 240 (nouveau) and Décret n° 2025-0732/PT-RM du 29.10.2025 (JO 2025-31 bis) art. 1er and annex, art. 2 (base: turnover excluding taxes), from 29.10.2025: " ++ s

def iscpRule (gd : Good) (bp : Int) (s : String) : ExciseRule :=
  { good := gd, name := iscpName, adValoremBp := bp, valueBase := .beforeTax, vatBp := 1800,
    validFrom := some dec2025_0732Day, statute := iscpStatute s }

def iscpRules : List ExciseRule :=
  [iscpRule .beer 5000 "beers (22.03) 50 %", iscpRule .wine 5000 "wines and other fermented drinks (22.04-22.06) 50 %",
   iscpRule .spirits 5000 "spirits (22.07-22.08) 50 %",
   iscpRule .tobaccoOther 4500 "cigars, cigarillos and other tobacco 45 %"]

def declaredIscpGood (spend : Spend) (extra : SpendX) : Bool :=
  ((spend.good == .beer || spend.good == .wine || spend.good == .spirits || spend.good == .nonAlcoholic) &&
    MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«statutoryExciseValue») ||
  (spend.good == .cigarettes && (MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«range12StatutoryValue» || MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«range3StatutoryValue»))

def declaredIscpAssessment (input : CanonGlobal) (spend : Spend) (extra : SpendX) (customs : CustomsX) : Option (Int × String) := do
  guard (declaredIscpGood spend extra && !extra.imported && spend.amount ≥ 0 && spend.quantity ≥ 0)
  guard (customs.origin == TaxKernel.Global.OriginIn.absent || customs.origin == TaxKernel.Global.OriginIn.domestic || customs.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.ML))
  guard (input.year == 2025 || input.year == 2026)
  let day ← if extra.date.text.isEmpty then pure 0 else do
    let (year, month, day) ← isoYmd? extra.date.text
    guard (year == input.year && (extra.date.text.splitOn "-").map String.length == [4, 2, 2])
    pure (100 * month + day)
  let baseLaw := "CGI arts. 241–243, première livraison intérieure ; base légale déclarée. "
  if spend.good == .nonAlcoholic then
    guard (customs.hsRaw.code? == some "2202901000")
    return (divR .down (spend.amount * 15) 100, baseLaw ++ "Décrets 2022-0555 et 2025-0732/PT-RM, art. 1er et annexes, 22.02.90.10.00 : autres boissons contenant une forte dose de caféine de type « Boissons énergisantes », 15 %.")
  if spend.good != .cigarettes then
    return (divR .down (spend.amount * 50) 100, baseLaw ++ "Décrets 2022-0555 et 2025-0732/PT-RM, art. 1er et annexes : boissons alcoolisées des positions 22.03–22.08, 50 %.")
  let rangeThree := MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«range3StatutoryValue»
  if input.year == 2025 && day > 0 && day < 1029 then
    return (divR .down (spend.amount * (if rangeThree then 27 else 37)) 100, baseLaw ++ "Décret 2022-0555/PT-RM, art. 1er et annexe, position 24.02 : cigarettes de la gamme 1 & 2, 37 % ; gamme 3, 27 %.")
  guard (input.year == 2026 || day ≥ 1201)
  return (divR .down (spend.amount * (if rangeThree then 30 else 45)) 100, baseLaw ++ "Décret 2025-0732/PT-RM, arts. 1–2 et annexe, position 24.02 : cigarettes de la gamme 1&2, 45 % ; gamme 3, 30 %.")

def iscpCharges (input : CanonGlobal) : List Charge :=
  (consumptionC input).flatMap fun (spend, extra, customs) =>
    match declaredIscpAssessment input spend extra customs with
    | some (due, law) => [charge .excise "Excise: declared statutory facts" spend.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := law)]
    | none => if declaredIscpGood spend extra || spend.good == .cigarettes || spend.good == .nonAlcoholic then [] else
        (iscpRules.filter (fun rule => rule.appliesTo input.year spend extra)).map (fun rule => rule.toCharge input.year spend extra)

def iscp : Family :=
  { (exciseRuleFamily iscpName iscpRules) with run := fun _ input _ => iscpCharges input }

/-- What the ISCP family does not compute. -/
def iscpNotes (g : CanonGlobal) : List String :=
  let gs := [Good.beer, Good.wine, Good.spirits, Good.cigarettes, Good.tobaccoOther, Good.nonAlcoholic]
  if !(g.consumption.any fun s => gs.contains s.good) then [] else
  (if g.year == 2025 && (consumptionX g).any (fun (spend, extra) => spend.good != .cigarettes && spend.good != .nonAlcoholic && gs.contains spend.good && !declaredIscpGood spend extra) then [iscpName ++ ": earlier retail-basket bases are not determined; undated ordinary alcohol and other-tobacco baskets apply the later schedule for 64/365 of the year"] else []) ++
  (if (consumptionX g).any (fun (spend, extra) => spend.good == .cigarettes && !declaredIscpGood spend extra) then
    [iscpName ++ ": cigarettes: statutory range and assessment base not specified; duty not computed"] else []) ++
  (if (consumptionC g).any (fun (spend, extra, customs) => declaredIscpGood spend extra && spend.good != .nonAlcoholic && (declaredIscpAssessment g spend extra customs).isNone) then
    [iscpName ++ ": declared value outside supported domestic release, date or amount conditions; duty not computed"] else []) ++
  (if (consumptionC g).any (fun (spend, extra, customs) => spend.good == .nonAlcoholic && (declaredIscpAssessment g spend extra customs).isNone) then [iscpName ++ ": non-alcoholic drink without supported domestic base and tariff classification; duty not computed"] else []) ++
  ["the ISCP on coffee (10 %), kola nuts (20 %), cosmetics (10 %), plastic bags (10 %) and other annex products is not modelled (no basket line)"]

-- 11 800 F paid (VAT 18 % incl.): net 10 000; spirits value 10 000 / 1,5 = 6 666, 50 % = 3 333;
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (iscpRule .spirits 5000 "").dutyOn { good := .spirits, amount := 11800, quantity := 1000 } {} == 3333
-- the window: 64 days of 2025 (29.10-31.12), all of 2026, none of 2024
#guard (iscpRule .beer 5000 "").windowDays 2025 == 64
#guard (iscpRule .beer 5000 "").windowDays 2026 == 365
#guard (iscpRule .beer 5000 "").windowDays 2024 == 0

def iscpT (y : Nat) : CanonGlobal :=
  { id := "h", year := y, household := { id := "h" },
    consumption := [{ good := .spirits, amount := 11800, quantity := 1000, abvBp := 4000 },
                    { good := .food, amount := 11800 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (iscp.run [] (iscpT 2026) []).map (·.due) == [3333]
#guard (iscp.run [] (iscpT 2024) []).map (·.due) == []
#guard ((iscp.run [] (iscpT 2025) []).map (·.due)).length == 1
#guard (iscpNotes (iscpT 2025)).length == 2
#guard (iscpNotes (iscpT 2026)).length == 1
#guard iscpNotes { iscpT 2025 with consumption := [{ good := .food, amount := 100 }] } == []

end MlGlobal
