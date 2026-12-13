import TzGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead
import TzGlobal.FamilyIds

/-!
Mainland Tanzania, resident individuals, 2025 and 2026.
Income Tax Act Cap. 332 R.E. 2023 ss. 6(2), 9(2)(a), 9(3)(a),
61, 105, 111(1)(b), 112; First Schedule paras. 1(1), 4(b)(ii).
Official held The_Income_Tax_Act.pdf, TRA index
https://www.tra.go.tz/resource-center/8, SHA256
 a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
Final scope: "interest paid by financial institution to a resident individual
where the interest is paid with respect to a deposit held with the institution",
other than "interest received by the individual in conducting a business"
or foreign-source interest of the individual referred to in s. 6(2).
Rate: "in the case of interest, rent or a commuted pension paid to a resident
withholdee ... ten percent". Section 112: "entitled to a tax credit in an amount
equal to the tax treated as paid". Withholding and assessment balance are
separate charges, so the total includes source tax exactly once.
FA2024 s.46, FA2025 s.60 and FA2026 s.27 leave paras.1(1),4(b)(ii)
unchanged; their Income Tax Parts do not amend s.111(1)(b) or s.112.
These are national Mainland rules. Payer/instrument/business facts are read
on income records or incomePayers.interest; no matching facts means the
assessment classification is unresolved, rather than an asserted final tax.
-/
namespace TzGlobal.ResidentInterest
open TaxKernel TaxKernel.Global Lean

def payerMeta (g : CanonGlobal) : Json :=
  (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name

def items (g : CanonGlobal) : List (Income × Json × String) :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList
  let detailed := g.incomes.zipIdx.filterMap fun (x, i) =>
    if x.kind == .interest && x.amount > 0 then
      some (x, raw.getD i Json.null, s!"income {i + 1}") else none
  let aggregate := (TzGlobal.MF.split g g.household.interest).filterMap fun (i, x) =>
    let inc : Income := { kind := .interest, amount := x, person := i, foreign := TaxKernel.K.«foreign».bool (payerMeta g), withheld := 0 }
    if x > 0 then some (inc, payerMeta g, s!"household interest adult {i + 1}") else none
  detailed ++ aggregate

def bool? (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with | .ok (.bool b) => some b | _ => none

def financial (j : Json) : Bool :=
  TaxKernel.K.«payer».str j == "bank" || TaxKernel.K.«financialInstitution».bool j

/-- 0: unresolved; 1: ordinary; 2: final qualifying deposit; 3: exempt. -/
def scope (x : Income) (j : Json) : Nat :=
  if x.foreign && TaxKernel.K.«yearsResident».int j 99 <= 2 then 3
  else if TaxKernel.K.«exempt».bool j then 0
  else if financial j && TaxKernel.K.«instrument».str j == "deposit"
      && bool? j "business" == some false then 2
  else if TaxKernel.K.«business».bool j || TaxKernel.K.«instrument».str j == "loan"
      || bool? j "financialInstitution" == some false
      || (["company", "individual", "government"].contains (TaxKernel.K.«payer».str j) && !financial j)
      || (x.foreign && TaxKernel.K.«yearsResident».int j 99 > 2) then 1
  else 0

def withholding (x : Income) (j : Json) : Int :=
  if x.withheld > 0 then x.withheld
  else if TaxKernel.K.«withheld».int j > 0 then TaxKernel.K.«withheld».int j
  else if !x.foreign && TaxKernel.K.«payerResident».bool j
      && (financial j || TaxKernel.K.«payer».str j == "company" || TaxKernel.K.«payer».str j == "government")
    then pos x.amount * 1000 / 10000 else 0

/-- Actual wages alone bear the modelled employee contribution. Interest is
not rewritten to wages and receives no fictitious retirement deduction. -/
def ordinaryBase (g : CanonGlobal) (i : Nat) : Int :=
  let a := g.household.adults.getD i { age := 40 }
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Json.null
  (TzTax.person { a with pension := TzTax.pensionAmount a raw } (TaxKernel.K.«tzApprovedFundMember».bool raw true)).total + pos a.selfEmployment

/-- ITA Cap. 332 s. 105 (1) and First Schedule para. 4 (b) (ii): « Where a resident person (a) pays a dividend, interest,
natural resource payment, rent or royalty; and (b) the payment has a source in the United Republic ... the person shall
withhold income tax from the payment »; « interest or rent paid to a non-resident withholdee - ten percent ». The
recipient is a non-resident when the household or the line says `taxResident` = false or the adult `resident` = false;
a household aggregate and a record not marked `foreign` have their source in the United Republic. The tax withheld is
the non-resident's tax on that interest (final withholding payment, s. 86). -/
def nonResident (g : CanonGlobal) (i : Nat) : Bool :=
  bool? g.household.raw "taxResident" == some false || bool? g.raw "taxResident" == some false
  || bool? (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Json.null) "resident" == some false

def supported (g : CanonGlobal) (x : Income) : Bool :=
  x.person < g.household.adults.length
  && !nonResident g x.person
  && TaxKernel.K.«region».str g.household.raw != "zanzibar"
  && TaxKernel.K.«region».str g.raw != "zanzibar"
  && bool? g.household.raw "taxResident" != some false
  && bool? g.raw "taxResident" != some false

def charges (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let xs := items g
  let finals := xs.flatMap fun (x, j, event) =>
    if supported g x && scope x j == 2 then
      [charge .pit "Final tax on qualifying financial-institution deposit interest" x.amount id
        (fun a => pos a * 1000 / 10000) (event := event)
        (statute := "ITA Cap.332 s.111(1)(b); First Schedule para.4(b)(ii), 10%")]
    else []
  let source := xs.flatMap fun (x, j, event) =>
    let w := withholding x j
    if supported g x && scope x j != 2 && scope x j != 3 && w > 0 then
      [flatCharge .pit "Source withholding on interest" w (event := event)
        (statute := "ITA Cap.332 s.105; First Schedule para.4(b)(ii)") (base := x.amount)] else []
  let assessed := g.household.adults.zipIdx.flatMap fun (_, i) =>
    let ordinary := xs.filter fun (x, j, _) => supported g x && x.person == i && scope x j == 1
    let amount := isum (ordinary.map fun (x, _, _) => pos x.amount)
    let credit := isum (ordinary.map fun (x, j, _) => withholding x j)
    let base := ordinaryBase g i
    let gain := TzTax.gainSplit g.household i (TzTax.taxableCapitalGains g.household)
    let special := TzTax.gainSplit g.household i (TaxKernel.K.«tzShareSecurityNetGains».int g.household.raw)
    let due := TzTax.taxWithGains (base + amount) gain special - TzTax.taxWithGains base gain special
    if amount <= 0 then [] else
      [{ (flatCharge .pit "Ordinary interest assessment after source-tax credit" (due - credit)
        (event := s!"adult {i + 1}") (statute := "ITA Cap.332 ss.9,112; First Schedule para.1(1)")
        (base := amount)) with gross := due, credit := credit }]
  let nonRes := xs.flatMap fun (x, j, event) =>
    if x.person < g.household.adults.length && nonResident g x.person && !x.foreign && !TaxKernel.K.«exempt».bool j then
      [charge .pit "Withholding tax on interest paid to a non-resident (10 %, final)" x.amount id
        (fun a => pos a * 1000 / 10000) (event := event)
        (statute := "ITA Cap.332 s.105(1); First Schedule para.4(b)(ii), 10%; final withholding payment (s.86)")]
    else []
  finals ++ source ++ assessed ++ nonRes

def notes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  (items g).filterMap fun (x, j, event) =>
    if x.person < g.household.adults.length && nonResident g x.person then
      (if x.foreign then some s!"1100 interest {event}: foreign-source interest of a non-resident is outside the Act" else none)
    else if !supported g x then some s!"1100 interest {event}: person, Mainland or resident scope unsupported"
    else if scope x j == 0 then
      some s!"1100 interest {event}: assessment not computed; financial-institution deposit, business or foreign-source qualification not established (ITA s.111(1)(b)); any source withholding is separate"
    else none

def oldTax : String := "Final withholding tax on interest to resident individuals (10 %)"

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map (fun f =>
      if f.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents then { f with run := fun _ _ _ => [] }
      else if f.id == some TzGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads then
        { f with run := fun args g prev => (f.run args g prev).filter (fun c => c.tax != oldTax) }
      else f) ++ [{ name := "1100 Resident interest assessment", covers := [], run := fun _ g _ => charges g }],
    unsupported := fun args g => m.unsupported args g ++ notes g }

end TzGlobal.ResidentInterest
