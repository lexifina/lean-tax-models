import BETax.Legacy
import TaxKernel.Global

namespace BeGlobal
open TaxKernel TaxKernel.Global Lean

/-! 2025 fix (builder 5, 2025-fix protocol; theory2026 finding, FIXES_2025 BE): Famiris family allowances of a family
with children born before 01/12/2019 and later ones. Barème Famiris 01/02/2025 (`germanic/be/refs/famiris_2025-02-01.txt`
l. 310), footnote (3): "Le nombre d'enfants bénéficiaires pris en compte en décembre 2019 et le supplément d'âge de
décembre 2019 ne peuvent à aucun moment augmenter après le 31 décembre 2019"; famiris.brussels: "Famiris vous verse
toujours le montant le plus élevé". The 1.x `BETax.famiris` (vendored, not edited) pays the Brussels amounts to the
whole family once one child was born later; here the children of December 2019 keep their transitional amounts, ranked
among themselves, when higher than their Brussels amounts, and the later children get the Brussels amounts. Only the
PIT line's `benefits`, `familyAllowanceCents` and `famirisTransitional` change; legacy mode keeps the 1.x line. -/

/-- The Brussels amounts of the children selected by `sel`, in the whole family (as `BETax.famNewMonth`). -/
def famNewMonthSel (b : BETax.FamBareme) (income : Int) (ages : List Nat) (mono : Bool) (y0 : Nat) (sel : Nat → Bool) : Int :=
  let n := ages.length
  let anySoc := ages.any fun a => BETax.famSocial b income n mono a > 0
  sumInts ((ages.filter sel).map fun a =>
    let soc := BETax.famSocial b income n mono a
    let base := if a ≤ 11 || (n = 1 && !anySoc) then b.base011 else b.base1217
    let ded := if a ≥ y0 then b.deduct else 0
    if a ≥ 25 then 0 else base - ded + soc)

def famiris25 (income : Int) (ages0 : List Nat) (mono frozen : Bool) (P : BETax.YearP) : Int × Bool :=
  let ages := ages0.filter (· < 25)
  let y0 : Nat := P.year - 2019
  if ages.all (· ≥ y0) || !ages.any (· ≥ y0) then BETax.famiris income ages0 mono frozen P else
  let newY := sumInts (P.famMonths.map fun b => BETax.famNewMonth b income ages mono y0)
  let newOld := sumInts (P.famMonths.map fun b => famNewMonthSel b income ages mono y0 (· ≥ y0))
  let oldO := sumInts (P.famMonths.map fun b => BETax.famOldMonth b income (ages.filter (· ≥ y0)) mono frozen y0)
  let july := sumInts (ages.map (BETax.julyAgeSuppOf P.julyAmts))
  if oldO > newOld then (oldO + (newY - newOld) + july, true) else (newY + july, false)

/-- The 1.x line with the allowances of `famiris25` (the parameters and inputs `BETax.compute` gives `famiris`). -/
def fixFam (args : List String) (c : HouseholdLine) (o : Out) : Out :=
  let op := BETax.parseOpts args
  let P0 := BETax.yearP c.year
  let P0' := if op.euromod then P0.atJune else P0
  let P1 := if op.eurostat then P0'.startOfYear else P0'
  let P := if op.janTable then P1.janOnly else P1
  let cohab := c.isCouple && !c.married && (c.bool? "cohabiting").getD false
  let mono := c.adults.length = 1 || (c.isCouple && !c.married && !cohab)
  let famIncome := sumInts (c.adults.map fun a =>
    let w := BETax.cents a.wages
    let (onss, ba, bb) := BETax.onssYear w P
    let ssc := onss - ba - bb
    let profS := BETax.afterForfait (BETax.cents a.selfEmployment) P
    pos (w - ssc) + BETax.hu (pos profS * 100) 80 + pos (BETax.cents a.pension))
  let (fam, oldReg) := famiris25 famIncome (c.children.map (·.age)) mono op.frozenAge P
  if fam == (BETax.famiris famIncome (c.children.map (·.age)) mono op.frozenAge P).1 then o else
  { o with benefits := BETax.euros fam,
           detail := o.detail.map fun (k, v) =>
             if k == "familyAllowanceCents" then Out.d k fam else if k == "famirisTransitional" then Out.dBool k oldReg else (k, v) }

/-- CIR92 art133 al2, first indent, income2025/2026: «aucune personne autre
que les enfants, ascendants et collatéraux jusqu'au deuxième degré ... ne fait
partie du ménage ... au1erjanvier de l'exercice d'imposition».
The ordinary two-adult unmarried household contains a partner; the additional
low-income supplement is unavailable. A fully qualified permitted-person
household is an explicit exception. The basic isolated-taxpayer supplement
remains available in these years; its separate restriction starts only AI2030.
Official historical source/version/hash and conditions: owners/BE/SOURCES.md. -/
def parentAdditionalExcluded (c : HouseholdLine) : Bool :=
  !c.married && c.nChildren > 0 &&
    ((c.isCouple && !(c.bool? "beParentHouseholdPersons133Permitted").getD false) ||
      (c.bool? "beParentHouseholdOtherPerson").getD false)

def parentDetailInt (o : Out) (key : String) : Int :=
  match o.detail.lookup key with
  | some (Json.num n) => n.mantissa
  | _ => 0

/-- Update the tax position only; the social and family-allowance bases stay
unchanged. Rates and rounding use the existing country functions in both years. -/
def updateParentTax (o : Out) (basic exempt etat credit : Int) (kidsTo : Nat) : Out :=
  let red := BETax.reduit etat
  let regional := BETax.regionalTax red
  let municipal := BETax.pctBp (parentDetailInt o "communeBp") (red + regional)
  let federal := parentDetailInt o "federalCents" + red - parentDetailInt o "impotEtatReduitCents" +
    parentDetailInt o "childCreditCents" - credit
  if federal == parentDetailInt o "federalCents" &&
      municipal == parentDetailInt o "municipalCents" &&
      credit == parentDetailInt o "childCreditCents" then o else
  { o with
    incomeTax := BETax.euros federal,
    surtaxes := (o.surtaxes.map fun (k, v) =>
      (k, if k == "regionalBrussels" then BETax.euros regional else v)),
    localIncomeTax := BETax.euros municipal,
    detail := (o.detail.map fun (k, v) =>
      if k == "basicTaxCents" then Out.d k basic
      else if k == "exemptSumTaxCents" then Out.d k exempt
      else if k == "impotEtatCents" then Out.d k etat
      else if k == "impotEtatReduitCents" then Out.d k red
      else if k == "regionalCents" then Out.d k regional
      else if k == "municipalCents" then Out.d k municipal
      else if k == "federalCents" then Out.d k federal
      else if k == "childCreditCents" then Out.d k credit
      else if k == "childrenToAdult" then Out.d k (kidsTo : Int)
      else if k == "taxBeforeCredits" then Out.d k (BETax.euros basic) else (k, v)),
    unsupported := o.unsupported ++
      ["CIR92art133al2 additional-parent allowance: disqualifying co-resident household person; ordinary partner contract, January1assessment-year facts assumed; permitted-person exception requires full statutory facts. Basic isolated-taxpayer allowance unchanged."] }

/-- Re-evaluate the two separately assessed positions with only the additional
supplement disabled. No financial amount or generated PIT file is changed. -/
def fixParentAdditional25 (args : List String) (c : HouseholdLine) (o : Out) : Out :=
  if c.year < 2022 || c.year > 2025 || !parentAdditionalExcluded c ||
      (c.bool? "nonResident").getD false then o else
  let op := BETax.parseOpts args
  let P0 := BETax.yearP c.year
  let P0' := if op.euromod then P0.atJune else P0
  let P1 := if op.eurostat then P0'.startOfYear else P0'
  let P := if op.janTable then P1.janOnly else P1
  let restricted := { P with spExtraFull := 0 }
  let profs := c.adults.map fun a =>
    let w := BETax.cents a.wages
    let (onss, ba, bb) := BETax.onssYear w P
    BETax.afterForfait (w - onss + ba + bb) P +
      BETax.afterForfait (BETax.cents a.selfEmployment) P + BETax.cents a.pension
  let position := match profs with
    | [p] => BETax.single p p c.nChildren (c.childrenUnder 3) true restricted
    | [p1, p2] =>
      let first := BETax.combine
        (BETax.single p1 p1 c.nChildren (c.childrenUnder 3) true restricted)
        (BETax.single p2 p2 c.nChildren (c.childrenUnder 3) false restricted) [p1, p2] 0
      let second := BETax.combine
        (BETax.single p1 p1 c.nChildren (c.childrenUnder 3) false restricted)
        (BETax.single p2 p2 c.nChildren (c.childrenUnder 3) true restricted) [p1, p2] 1
      if second.impotEtat - second.childCredit < first.impotEtat - first.childCredit then second else first
    | _ => BETax.single 0 0 0 0 false restricted
  updateParentTax o position.basic position.exemptTax position.impotEtat position.childCredit position.childrenTo

def country25 : Country :=
  { BETax.country with computeWith := fun args c => fixParentAdditional25 args c (fixFam args c (BETax.country.computeWith args c)) }

/-- The 1.x model with the 2025 Famiris fix (2025-fix protocol). -/
def base : GlobalModel := GlobalModel.ofCountry country25

-- five children born before 01/12/2019 (16, 13, 17, 10, 14) and one aged 5 at the end of 2025 (born later):
-- household income 120 000 / 50 000: the five keep the transitional amounts (1.x: 13 568,69 / 20 003,63 with the
-- Brussels amounts for all six); 30 000: the Brussels amounts are higher, as in the 1.x line
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard famiris25 12000000 [16, 13, 17, 10, 14, 5] false false BETax.p2025 == (2158747, true)
#guard BETax.famiris 12000000 [16, 13, 17, 10, 14, 5] false false BETax.p2025 == (1356869, false)
#guard famiris25 5000000 [16, 13, 17, 10, 14, 5] false false BETax.p2025 == (2265996, true)
#guard famiris25 3000000 [16, 13, 17, 10, 14, 5] false false BETax.p2025 == BETax.famiris 3000000 [16, 13, 17, 10, 14, 5] false false BETax.p2025
-- all children of December 2019, or none: the 1.x amounts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [3000000, 12000000].all fun i => famiris25 i [16, 13, 17, 10, 14, 6] false false BETax.p2025 == BETax.famiris i [16, 13, 17, 10, 14, 6] false false BETax.p2025
#guard [3000000, 12000000].all fun i => famiris25 i [5, 3] true false BETax.p2025 == BETax.famiris i [5, 3] true false BETax.p2025

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end BeGlobal
