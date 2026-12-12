import RuGlobal.GiftProperty
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Resident fixed-profit CFC election, 2025/2026: Tax Code227.2(2),210(2.1)(8),
224(1),225(1),232(1),309.1(11). Official versions, original words and conditions:
owners/RU/CFC_FIXED_PROFILE.md. The explicit company count refers to the statutory
period; the existing election flag denotes a valid applicable election. -/
namespace RuGlobal.CfcFixed
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def companyCount (a : Json) : Option Nat :=
  (a.getObjValAs? Nat "ruCfcCompanyCount").toOption.bind fun n =>
    if n > 0 then some n else none

/-- 227.2(2), from2025: «одной ... 27 990 000 рублей»;
«двух ... 52 718 000 рублей»; «трех или четырех ... увеличивается на 22 727 300 рублей
... начиная с третьей»; «пяти и более ... 120 899 900 рублей». -/
def fixedBase (n : Nat) : Int :=
  if n == 1 then 27990000 else if n == 2 then 52718000
  else if n < 5 then 52718000 + ((n : Int) - 2) * 22727300 else 120899900

def active (g : CanonGlobal) (i : Nat) : Bool :=
  let a := ((TaxKernel.K.«adults».arr (hhJ g)).toList)[i]?.getD Json.null
  TaxKernel.K.«cfcFixedProfit».bool a && (companyCount a).isSome

/-- Existing ordinary wage/rent base; other income combinations remain unresolved. -/
def bases (m : GlobalModel) (g : CanonGlobal) (i : Nat) : Option (Int × Int) :=
  if g.entity == .company || !RuGlobal.GiftProperty.inYear g || !active g i ||
      !RuGlobal.GiftProperty.ordinary g i then none else
  let c := m.route g
  if !((TaxKernel.K.«children».arr (hhJ g)).toList).isEmpty || c.interest != 0 || c.rentalIncome < 0 ||
      !c.adults.all (fun a => a.selfEmployment == 0 && a.pension == 0 && a.wages >= 0) ||
      !g.incomes.all (fun r => r.kind == .dividend || r.kind == .rent) then none else
  let a := ((TaxKernel.K.«adults».arr (hhJ g)).toList)[i]?.getD Json.null
  match companyCount a, c.adults[i]? with
  | some n, some adult =>
    let rent := if c.adults.length == 1 then c.rentalIncome else
      if i == 0 then half1 c.rentalIncome else half2 c.rentalIncome
    some (fixedBase n, adult.wages + rent)
  | _, _ => none

def oldCharge (ch : Charge) (i : Nat) : Bool :=
  ch.oecd == .pit && ch.tax == "НДФЛ: прибыль контролируемой иностранной компании" &&
    ch.event == s!"adult {i + 1}"

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g prev =>
    (f.run args g prev).filter fun ch =>
      !(g.household.adults.zipIdx.any fun (_, i) => (bases m g i).isSome && oldCharge ch i) }

def charges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  g.household.adults.zipIdx.filterMap fun (_, i) =>
    match bases m g i with
    | none => none
    | some (fixed, main) =>
      some (flatCharge .pit "НДФЛ: фиксированная прибыль контролируемых иностранных компаний"
        (RuTax.taxOn RuTax.sched (main + fixed) - RuTax.taxOn RuTax.sched main)
        (event := s!"fixed CFC adult {i + 1}") (base := fixed)
        (statute := "НК РФ ст.227.2(2),210(2.1)(8),224(1),225(1),232(1),309.1(11),52(6): фиксированная прибыль по числу КИК; совокупная годовая основная база;2025/2026"))

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (_, i) =>
    if !active g i then none else
    if (bases m g i).isSome then
      some (s!"1100 Fixed CFC adult {i + 1}: supplied count and valid applicable election; resident wage/rent profile, no child deductions or other ordinary-income families; fixed base has no CFC foreign-tax credit.")
    else some (s!"1100 Fixed CFC adult {i + 1}: year/status or other ordinary-income/deduction profile unresolved; prior CFC computation retained without certification (grade C)")

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFamily m) ++
      [{ name := "1100 НДФЛ: фиксированная прибыль КИК", covers := [.pit], run := fun _ g _ => charges m g }]
    unsupported := fun args g => m.unsupported args g ++ notes m g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }
end RuGlobal.CfcFixed
