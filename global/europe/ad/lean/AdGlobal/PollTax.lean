import AdGlobal.FamilyReceipts
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  (TaxKernel.K.«adults».arr g.household.raw).toList ++ (TaxKernel.K.«children».arr g.household.raw).toList

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | _ => false

def status (j : Json) : String :=
  match j.getObjVal? TaxKernel.K.«adFocStatus».name with
  | .error _ => "ordinary"
  | .ok (.str s) => s
  | _ => "unresolved"
def excluded (j : Json) : Bool :=
  ["censusCeasedBeforeYear", "disabilityExempt", "coprince"].contains (status j)

def parish (g : CanonGlobal) (j : Json) : String :=
  if TaxKernel.K.«region».hasEntry j then TaxKernel.K.«region».str j
  else if TaxKernel.K.«adLivesSeparately».bool j then ""
  else TaxKernel.K.«region».str g.household.raw

def alv (g : CanonGlobal) (j : Json) : Bool :=
  ["Andorra la Vella", "andorra-la-vella"].contains (parish g j)

def fullYear (g : CanonGlobal) (j : Json) : Bool :=
  [j, g.household.raw].all fun p =>
    !TaxKernel.K.«months».hasEntry p || (AdTax.relativeWhole p "months" true && TaxKernel.K.«months».int p == 12)

def reason (g : CanonGlobal) (j : Json) : String :=
  if !alv g j then "missing or unhandled census parish; its resident levy not computed"
  else if excluded j then "" else
  if status j != "ordinary" || !fullYear g j then
    "census change, partial period or unresolved status; monthly assessment not computed"
  else if !AdTax.relativeWhole j "age" true then "actual whole age at January1 accrual missing or malformed; resident levy not computed"
  else ""

def liable (g : CanonGlobal) (j : Json) : Bool :=
  !excluded j && (reason g j).isEmpty && TaxKernel.K.«age».int j >= 18 && TaxKernel.K.«age».int j <= 65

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
/-! O6C probe pins (13 Dec 2026), 2026 key. Text: Andorra la Vella ordinacio tributaria 2026 arts. 47/48,
owners/AD/POLL_REVIEW.md: «major de 17 anys i menor de 66 anys», «30,00 euros» per censused resident. -/
def o6cDue (ages : List Nat) : List Int :=
  let ad := ",".intercalate (ages.map fun a => "{\"wages\":30000,\"age\":" ++ toString a ++ "}")
  match (Json.parse ("{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"region\":\"Andorra la Vella\",\"adults\":[" ++ ad ++ "]}}")).bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]
-- provenance: statute (art. 48(3) ages 18..65 liable; 30,00 EUR each: 1 x 30 = 30; 3 x 30 = 90; 17 and 66 not liable -> no charge)
#guard o6cDue [18] == [30]
#guard o6cDue [65] == [30]
#guard o6cDue [17] == []
#guard o6cDue [66] == []
#guard o6cDue [18, 65] == [60]
-- provenance: property (a full calendar year stated as "months":12 is the ordinary full-year case: one adult 40 -> 30)
#guard (match (Json.parse "{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"region\":\"Andorra la Vella\",\"months\":12,\"adults\":[{\"wages\":30000,\"age\":40}]}}").bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]) == [30]
def o6cDueKids (adultAge : Nat) (kidAges : List Nat) : List Int :=
  let ks := ",".intercalate (kidAges.map fun a => "{\"age\":" ++ toString a ++ "}")
  match (Json.parse ("{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"region\":\"Andorra la Vella\",\"adults\":[{\"wages\":30000,\"age\":" ++ toString adultAge ++ "}],\"children\":[" ++ ks ++ "]}}")).bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]
-- provenance: statute (art. 48(3): adult 40 and child 18 liable, child 17 not: 2 x 30 = 60; with 18 and 19: 3 x 30 = 90)
#guard o6cDueKids 40 [17, 18] == [60]
#guard o6cDueKids 40 [18, 19] == [90]
end AdGlobal.PollTax
