import GyGlobal.Model
import GyGlobal.Y2026.Model
import GyGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GyGlobal.model args
namespace GyGlobal.DeclaredConsumption
open Lean TaxKernel TaxKernel.Global

/-- ITA Cap.81:01 ss.5(a),16(1): the registered revenue/cost inputs substitute for net self-employment.
The caller supplies allowable costs; losses, social contributions and special tax regimes remain uncomputed. -/
def businessWarning : String :=
  "Business inputs: nonzero net self-employment takes precedence over revenue/cost inputs; separate business income may be omitted. Self-employed NIS, losses and presumptive or minimum tax are not calculated."

def businessPresent (hh : Json) : Bool :=
  ((TaxKernel.K.«adults».arr hh).toList).any fun a =>
    TaxKernel.K.«businessRevenue».int a != 0 || TaxKernel.K.«businessCosts».int a != 0

def businessNeeds (a : Json) : Bool :=
  let revenue := TaxKernel.K.«businessRevenue».int a
  let costs := pos (TaxKernel.K.«businessCosts».int a)
  revenue > costs && TaxKernel.K.«selfEmployment».int a == 0

def businessAdult (a : Json) : Json :=
  if businessNeeds a then
    a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«businessRevenue».int a - pos (TaxKernel.K.«businessCosts».int a)))
  else a

def businessHousehold (hh : Json) : Json :=
  let adults := TaxKernel.K.«adults».arr hh
  if adults.any businessNeeds then hh.setObjVal! TaxKernel.K.«adults».name (Json.arr (adults.map businessAdult)) else hh

def businessGlobal (j : Json) : Json :=
  match j.getObjVal? TaxKernel.K.«household».name with
  | .ok hh =>
    let updated := businessHousehold hh
    if updated == hh then j else j.setObjVal! TaxKernel.K.«household».name updated
  | .error _ => if TaxKernel.K.«entity».str j == "company" then j else businessHousehold j

def businessCanon (c : HouseholdLine) : HouseholdLine :=
  match parseCanon (businessHousehold c.raw) with
  | .ok updated => updated
  | .error _ => c

def businessScopeNote (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity == .household && businessPresent g.household.raw then [businessWarning] else []) }

def businessLegacy (args : List String) (c : HouseholdLine) : Out :=
  let updated := businessCanon c
  let result := if updated.year == 2026 then GyTax26.country.computeWith args updated
    else GyTax.country.computeWith args updated
  if businessPresent c.raw then { result with unsupported := result.unsupported ++ [businessWarning] }
  else result

/-- Disclose income kinds that the underlying household PIT does not compute. -/
def capitalScopeNote (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity == .household &&
          (g.household.interest != 0 || g.household.dividends != 0 ||
           g.household.rentalIncome != 0 || g.household.capitalGains != 0 ||
           (g.incomes.any fun i => (i.kind == .interest || i.kind == .dividend || i.kind == .rent) && i.amount != 0) ||
           (g.disposals.any fun d => AmerCommon.isLongListed d && d.gain != 0)) then
        ["Interest, dividends, rent and listed-share gains are not included in household income tax."] else []) }

/-- An insurer sector alone does not establish the statutory insurance class and location. -/
def insurerScopeNote (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      let sectors := (companySectors g).getD []
      m.unsupported args g ++
        (if g.entity == .company && sectors.contains "insurer" then
          ["Insurer sector does not establish Guyana insurance activity or long-term status; the ordinary rate and minimum tax exemption are not determined."] else []) }

/-- Generic supply categories do not settle the statutory utility, rent or transport classification. -/
def utilityScopeNote (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.consumption.any (fun s => s.amount != 0 && (s.good == .water || s.good == .electricity || s.good == .rent || s.good == .transport)) then
        ["VAT for water, electricity, rent or transport is not determined from the generic category; the current calculation treats these supplies as zero-rated or exempt."] else []) }

/-- Preserve existing scope warnings on the separately generated 2026 model. -/
def with2026ScopeNotes (d : DatedModel) : DatedModel :=
  { d with base := utilityScopeNote (insurerScopeNote (businessScopeNote (capitalScopeNote d.base))), years := d.years.map fun original =>
      let m := utilityScopeNote (insurerScopeNote (businessScopeNote (capitalScopeNote original)))
      if m.year == 2026 then
        { m with unsupported := fun args g => m.unsupported args g ++ GyGlobal.Social.unsupported args g ++
            (if g.entity == .company && g.company.dividendsReceived != 0 then
              ["dividends received: taxed in profit as given (exemption not modelled)"] else []) ++
            (if g.consumption.any (fun s => s.good == .food) then
              ["Food VAT is not determined: the food subtype is missing and the current calculation treats food as zero-rated."] else []) ++
            (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then
              ["treaty rates (s. 39 (3)) not modelled"] else []) }
      else m }

def original : DatedModel := with2026ScopeNotes (GyGlobal.HouseholdConcepts.dated GyGlobal.dated)

def dated : DatedModel :=
  { (GyGlobal.HouseholdConcepts.dated GyGlobal.dated) with base := GyGlobal.Consumption.withDeclaredExcise2025 GyGlobal.DeclaredConsumption.original.base }

def dated26 : DatedModel :=
  let original := GyGlobal.DeclaredConsumption.original
  { original with years := original.years.map fun m =>
      if (toString m.year) == "2026" then GyGlobal.Consumption.withDeclaredExcise2026 m else m }

def dated26Notes : DatedModel :=
  let original := GyGlobal.DeclaredConsumption.original
  { original with years := original.years.map fun m =>
      if (toString m.year) == "2026" then GyGlobal.Consumption.withExciseNotes2026 m else m }

def line (args : List String) (lawDate : Option String) (text : String) : String :=
  let original := GyGlobal.DeclaredConsumption.original
  match Json.parse text with
  | .error _ => yearsLine original.base original.forYear args lawDate text
  | .ok j =>
    let updated := businessGlobal j
    let input := if updated == j then text else Json.compress updated
    match parseGlobal updated with
    | .error _ => yearsLine original.base original.forYear args lawDate text
    | .ok g =>
      let w := lineWhen lawDate g
      let selected := if w.year == 2025 && w.eventYear == 2025 && GyGlobal.Consumption.declaredExcisePresent2025 g
        then dated
        else if w.year == 2026 && w.eventYear == 2026 && GyGlobal.Consumption.exciseMentioned2026 g
          then if GyGlobal.Consumption.declaredExcisePresent2026 g then dated26 else dated26Notes
          else original
      yearsLine selected.base selected.forYear args lawDate input

partial def loop (args : List String) (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let text ← h.getLine
  if text.isEmpty then return
  let text := text.trimAscii.toString
  if !text.isEmpty then o.putStrLn (TaxKernel.Global.withUnknownInputs text (guardLine lawDate (line args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine text))))
  loop args lawDate h o

def run (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← datedMain legacyMain (GyGlobal.HouseholdConcepts.dated GyGlobal.dated) args
  let o ← IO.getStdout
  loop rest lawDate (← IO.getStdin) o
  o.flush
  return 0
end GyGlobal.DeclaredConsumption

/-- Legacy household lines use the same 2026 PIT module as the dated global interface. -/
def legacyDated : TaxKernel.Country :=
  { GyTax.country with computeWith := fun args c =>
      GyGlobal.DeclaredConsumption.businessLegacy args c }

def main (args : List String) : IO UInt32 :=
  if args.contains "--global" then GyGlobal.DeclaredConsumption.run args
  else TaxKernel.worldMain legacyDated args
