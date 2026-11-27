import AdGlobal.FamilyReceipts

/-! Andorra la Vella parish ordinances, annual2025/2026, arts47/48:
"major de17 anys i menor de66 anys" at accrual; "28,69 euros" (2025),
"30,00 euros" (2026) per censused resident. Full calendar year only.
Age and region are the person's facts at January1; household region is the
ordinary common census address, never inferred from property or company situs.
Sources, conditions and precision: owners/AD/POLL_REVIEW.md. -/
namespace AdGlobal.PollTax
open Lean TaxKernel TaxKernel.Global

def current (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def people (g : CanonGlobal) : List Json :=
  (arrField g.household.raw "adults").toList ++ (arrField g.household.raw "children").toList

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | _ => false

def status (j : Json) : String :=
  match j.getObjVal? "adFocStatus" with
  | .error _ => "ordinary"
  | .ok (.str s) => s
  | _ => "unresolved"
def excluded (j : Json) : Bool :=
  ["censusCeasedBeforeYear", "disabilityExempt", "coprince"].contains (status j)

def parish (g : CanonGlobal) (j : Json) : String :=
  if has j "region" then strField j "region"
  else if boolField j "adLivesSeparately" then ""
  else strField g.household.raw "region"

def alv (g : CanonGlobal) (j : Json) : Bool :=
  ["Andorra la Vella", "andorra-la-vella"].contains (parish g j)

def fullYear (g : CanonGlobal) (j : Json) : Bool :=
  [j, g.household.raw].all fun p =>
    !has p "months" || (AdTax.relativeWhole p "months" true && intField p "months" == 12)

def reason (g : CanonGlobal) (j : Json) : String :=
  if !alv g j then "missing or unhandled census parish; its resident levy not computed"
  else if excluded j then "" else
  if status j != "ordinary" || !fullYear g j then
    "census change, partial period or unresolved status; monthly assessment not computed"
  else if !AdTax.relativeWhole j "age" true then "actual whole age at January1 accrual missing or malformed; resident levy not computed"
  else ""

def liable (g : CanonGlobal) (j : Json) : Bool :=
  !excluded j && (reason g j).isEmpty && intField j "age" >= 18 && intField j "age" <= 65

def charges (g : CanonGlobal) : List Charge :=
  if !current g || g.entity == .company then [] else
  let count := ((people g).filter (liable g)).length
  if count == 0 then [] else
  let cents : Int := if g.year == 2025 then 2869 else 3000
  [charge .other "Impost tradicional del Foc i Lloc (Andorra la Vella)" (Int.ofNat count) id
    (fun n => divR .halfUp (n * cents) 100) (event := "represented full-year residents") (level := .local)
    (statute := s!"Andorra la Vella ordinacio tributaria{g.year},arts47/48; ages18-65 at January1; annual{cents}EURcents per censused person; sum exact cents before whole-euro presentation")]

def unsupported (g : CanonGlobal) : List String :=
  if !current g || g.entity == .company then [] else
  (people g).zipIdx.filterMap fun (j,i) =>
    let r := reason g j
    if r.isEmpty then none else some s!"ALV Foc i Lloc person {i+1}: {r}"

def family : Family :=
  { name := "6000 Andorra la Vella resident poll tax", covers := [.other], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    absent := m.absent.filter (fun a => a.oecd != .other)
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

-- Outside HouseholdConcepts: synthetic child income returns never create a second poll tax.
def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
end AdGlobal.PollTax
