import UzGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Uzbekistan 2025: social tax (3000/2200)

(B.) Tax Code (ЗРУ-599) art. 405: social tax 12 % of the wage bill (budget organisations 25 %), booked as an
employer social contribution (2200).

The obligatory funded-pension employee contribution (0.1 % of wages, OECD 2100 / sscEmployee) is computed in
UzTax/Basic.lean (art. 385 part 7; Law 702-II art. 10) and passes through the 1.x employeeSocial output field
into the 2.0 legacyCharges layer; it is NOT added again here to avoid double-counting.
-/

namespace UzGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Социальный налог (12 %)" a.wages pos (fun b => divR .down (1200 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Tax Code art. 405")) }

/-- Art. 408(1)(1): "не менее одной базовой расчетной величины в месяц".
UP-108 para. 2: "с 1 октября 2024 года ... базовую расчетную величину — 375 000 сумов";
UP-91 para. 3(b)(ii): "с 1 августа 2025 года ... базовую расчетную величину — 412 000 сумов";
UP-115 para. 3(b)(ii): "с 1 сентября 2026 года ... базовую расчетную величину — 440 000 сумов".
Held official sources and SHA256: ownuz/X-627b951b_FIXES.md. -/
def monthlyBase (year month : Nat) : Int :=
  if year == 2025 then (if month < 8 then 375000 else 412000)
  else if year == 2026 then (if month < 9 then 412000 else 440000)
  else 0

def monthListed (a : Lean.Json) (key : String) (month : Nat) (fallback : Bool) : Bool :=
  match a.getObjVal? key with
  | .ok (.arr xs) => xs.any fun x => match x with
      | .num n => numToInt n == (month : Int)
      | _ => false
  | _ => fallback

/-- A registered entrepreneur is present all year unless dated input says otherwise.
Active months mean legal liability periods, including months with no profit; suspended months
mean suspension notified to the tax authority (art. 408), not simply days without work. -/
def validRegistration (a : Lean.Json) (year : Nat) : Bool :=
  let y := TaxKernel.K.«entrepreneurRegistrationYear».nat a
  let m := TaxKernel.K.«entrepreneurRegistrationMonth».nat a
  y < year || (y == year && m >= 1 && m <= 12)

def liableMonth (a : Lean.Json) (year month : Nat) : Bool :=
  validRegistration a year &&
    (TaxKernel.K.«entrepreneurRegistrationYear».nat a != year ||
      month > TaxKernel.K.«entrepreneurRegistrationMonth».nat a) && -- art. 408: next month
    monthListed a "entrepreneurActiveMonths" month true &&
    !monthListed a "entrepreneurSuspendedMonths" month false

/-- Art. 408(4): certified pension entitlement or disability group I/II, "не менее 50 процентов".
The status inputs denote entitlement established by the specified certificate. Relief months
can delimit acquisition/cessation of that entitlement during the year. -/
def reducedMinimum (a : Lean.Json) (month : Nat) : Bool :=
  (TaxKernel.K.«oldAgePensionEligible».bool a || TaxKernel.K.«disabilityGroup».nat a == 1 ||
    TaxKernel.K.«disabilityGroup».nat a == 2) && monthListed a "socialMinimumReliefMonths" month true

def proprietorMinimum (a : Lean.Json) (year : Nat) : Int :=
  if !TaxKernel.K.«registeredEntrepreneur».bool a || TaxKernel.K.«hunarmandMember».bool a then 0 else
    sumInts ((List.range 12).map fun n =>
      let month := n + 1
      if liableMonth a year month then
        monthlyBase year month / (if reducedMinimum a month then 2 else 1)
      else 0)

def proprietorFamily (year : Nat) : Family :=
  { name := "2300 individual entrepreneur social tax", covers := [.sscSelf],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filterMap fun (_, i) =>
        let a := (TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null
        let due := proprietorMinimum a year
        if due == 0 then none else some (
          charge .sscSelf "Социальный налог индивидуального предпринимателя" due id id
            (event := s!"adult {i + 1}") (level := .social)
            (statute := if year == 2025 then
              "Tax Code art.408(1)(1),(4),(6),(9); UP-108 para.2, UP-91 para.3(b)(ii); 2025 monthly BRV"
            else "Tax Code art.408(1)(1),(4),(6),(9); UP-91 para.3(b)(ii), UP-115 para.3(b)(ii); 2026 monthly BRV"))) }

def families : List Family := [fam0, proprietorFamily 2025]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    (TaxKernel.K.«adults».arr g.household.raw).toList.filterMap fun a =>
      if !TaxKernel.K.«registeredEntrepreneur».bool a then none
      else if TaxKernel.K.«hunarmandMember».bool a then
        some "2300 Tax Code art.408(3)-(4): Hunarmand annual contribution not modelled"
      else if !validRegistration a g.year && TaxKernel.K.«entrepreneurRegistrationYear».nat a == g.year then
        some "2300 Tax Code art.408(6): entrepreneurRegistrationMonth (1-12) required for current-year registration"
      else if TaxKernel.K.«socialTaxWageBasisElection».bool a then
        some "2300 Tax Code art.408(12): voluntary assessment above the compulsory minimum not modelled"
      else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [12000]

end UzGlobal.Social
