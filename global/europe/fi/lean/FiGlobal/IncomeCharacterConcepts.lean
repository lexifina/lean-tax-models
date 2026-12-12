import FiGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory income character and assessment bases

The company fact is the deduction or exempt amount after the named corporate statute's tests. The adult fact is the
employment-remuneration base after contribution-law inclusions and exclusions. Absent or zero facts are neutral.
Only corporate-income or contribution/payroll charges are taken from an adjusted run.
-/
namespace FiGlobal.IncomeCharacterConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def companyDeduction (g : CanonGlobal) : Int := TaxKernel.K.«statutoryIncomeDeduction».int (companyJ g)
def companyActive (g : CanonGlobal) : Bool := companyDeduction g > 0
def adultJs (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def socialBase (j : Json) : Int := TaxKernel.K.«socialContributionAssessmentBase».int j
def socialActive (g : CanonGlobal) : Bool := (adultJs g).any fun j => socialBase j > 0
def adjustAdult (a : Adult) (j : Json) : Adult :=
  let x := socialBase j
  if x > 0 then { a with wages := x } else a
def adjustAdultJ (j : Json) : Json :=
  let x := socialBase j
  if x > 0 then j.setObjVal! TaxKernel.K.«wages».name (toJson x) else j
def alignAdults : List Adult → List Json → List Adult
  | a :: aa, j :: jj => adjustAdult a j :: alignAdults aa jj
  | aa, _ => aa
def adjusted (g : CanonGlobal) : CanonGlobal :=
  let js := adultJs g
  let hraw := g.household.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (js.map adjustAdultJ).toArray)
  let hh := { g.household with adults := alignAdults g.household.adults js, raw := hraw }
  let co := if companyActive g then { g.company with profit := g.company.profit - companyDeduction g } else g.company
  { g with household := hh, company := co, raw := g.raw.setObjVal! TaxKernel.K.«household».name hraw }
def socialCode (o : Oecd) : Bool := [.sscEmployee, .sscEmployer, .sscSelf, .payroll].contains o
def affected (g : CanonGlobal) (c : Charge) : Bool :=
  (companyActive g && c.oecd == .cit) || (socialActive g && socialCode c.oecd)
def relevant (g : CanonGlobal) (f : Family) : Bool :=
  (companyActive g && f.covers.contains .cit) || (socialActive g && f.covers.any socialCode)
def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if relevant g f then
        let original := f.run args g previous
        let changed := f.run args (adjusted g) previous
        original.filter (fun c => !affected g c) ++ changed.filter (affected g)
      else f.run args g previous }
/-- The PIT pension assessment is read in FiTax/FiTax26.persons, so the
statutory contribution feeds cash, TVL96 deduction and later tax bases together. -/
def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.IncomeCharacterConcepts
