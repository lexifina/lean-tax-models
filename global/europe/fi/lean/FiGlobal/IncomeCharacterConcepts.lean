import FiGlobal.Model
import TaxKernel.Global2.MultiYear

/-! # Statutory income character and assessment bases

The company fact is the deduction or exempt amount after the named corporate statute's tests. The adult fact is the
employment-remuneration base after contribution-law inclusions and exclusions. Absent or zero facts are neutral.
Only corporate-income or contribution/payroll charges are taken from an adjusted run.
-/
namespace FiGlobal.IncomeCharacterConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def companyDeduction (g : CanonGlobal) : Int := intField (companyJ g) "statutoryIncomeDeduction"
def companyActive (g : CanonGlobal) : Bool := companyDeduction g > 0
def adultJs (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def socialBase (j : Json) : Int := intField j "socialContributionAssessmentBase"
def socialActive (g : CanonGlobal) : Bool := (adultJs g).any fun j => socialBase j > 0
def adjustAdult (a : Adult) (j : Json) : Adult :=
  let x := socialBase j
  if x > 0 then { a with wages := x } else a
def adjustAdultJ (j : Json) : Json :=
  let x := socialBase j
  if x > 0 then j.setObjVal! "wages" (toJson x) else j
def alignAdults : List Adult → List Json → List Adult
  | a :: aa, j :: jj => adjustAdult a j :: alignAdults aa jj
  | aa, _ => aa
def adjusted (g : CanonGlobal) : CanonGlobal :=
  let js := adultJs g
  let hraw := g.household.raw.setObjVal! "adults" (Json.arr (js.map adjustAdultJ).toArray)
  let hh := { g.household with adults := alignAdults g.household.adults js, raw := hraw }
  let co := if companyActive g then { g.company with profit := g.company.profit - companyDeduction g } else g.company
  { g with household := hh, company := co, raw := g.raw.setObjVal! "household" hraw }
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
/-- Finland, national level. TyEL395/2006 sections5,72,150(1),153:
https://www.finlex.fi/fi/lainsaadanto/2006/395 (fetched2026-11-27).
Official HTML SHA2567a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
72: "palkkaa, jota vastaavasta työstä Suomessa olisi maksettava";
150(1): "Suomalaisen työnantajan on vakuutettava ... 5 §:n 1 ja 2 momentissa".
The existing socialContributionAssessmentBase is remuneration after the
contribution-law coverage/inclusion/exclusion tests; no foreign-work amount
is presumed to be insured. The key's positive assessed base replaces wages
for the employee pension too, which is booked by the PIT adapter, not a family.
ETK official Työeläkemaksut, captured19November2026; source and rate table:
https://www.etk.fi/suomen-elakejarjestelma/rahoitus-ja-sijoitustoiminta/tyoelakemaksut/
HTML SHA256f0c7958f686150e150a1dccfdea74b43eb6c7f14f7d67a5d4fbaa81001934eb0.
2025 employee columns <53 or >=63 /53-62: "TyEL | 24,85 | 7,15 | 8,65".
2026 employee column: "TyEL | 24,4 | 7,3". Employer-family assessment already
works. Other employee contributions, PIT deductions and medical tax bases
are not changed by this pension component. Existing age17-67/YEL exclusions
are retained; birth-month and higher birth-cohort ages need further facts. -/
def assessedPensionCents (year : Nat) (p : FiTax.Person) (w : Int) : Int :=
  if p.yel || p.age < 17 || p.age >= 68 then 0 else
  let rate := if year == 2026 then 730
    else if p.age >= 53 && p.age <= 62 then 865 else 715
  (FiTax.flatContribution "TyEL" rate).amount (max 0 w)

def pensionDeltaCents (c : Canon) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
  let js := (arrField c.raw "adults").toList
  ((FiTax.persons c).zipIdx).foldl (fun total (p, i) =>
    let j := js[i]?.getD Json.null
    let base := FiTax.centsField j "socialContributionAssessmentBase" 0
    if base <= 0 then total else
    total + assessedPensionCents c.year p base - assessedPensionCents c.year p p.wages) 0

def withPensionAssessment (c : Canon) (j : Json) : Json :=
  let delta := pensionDeltaCents c
  if delta == 0 then j else
  match j with
  | .obj _ =>
    let detail := j.getObjValD "detail"
    let persons := (arrField detail "persons").toList
    let before := if persons.isEmpty then 100 * intField j "employeeSocial"
      else persons.foldl (fun total p => total + intField p "contributionsCents" + intField p "medicalCents") 0
    let detail' := detail.setObjVal! "pensionAssessmentDeltaCents" (toJson delta)
    let out := j.setObjVal! "employeeSocial" (toJson (FiTax.toEur (before + delta)))
    out.setObjVal! "detail" detail'
  | _ => j

#guard assessedPensionCents 2025 { age := 40 } 5546200 == 396553
#guard assessedPensionCents 2025 { age := 56 } 5546200 == 479746
#guard assessedPensionCents 2026 { age := 40 } 5546200 == 404873
#guard assessedPensionCents 2026 { age := 56 } 5546200 == 404873
#guard assessedPensionCents 2026 { age := 40, yel := true } 5546200 == 0

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily
           pit := fun args c => withPensionAssessment c (m.pit args c) }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.IncomeCharacterConcepts
