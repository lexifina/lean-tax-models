import CvGlobal.Model
import CvGlobal.Y2026.Model
import CvGlobal.MF
-- statutory corrections (cover/MF): CvGlobal.MF.dated wraps CvGlobal.dated; further layers build on CvGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CvGlobal.model args
namespace CvGlobal.LocalConsumption
open Lean TaxKernel TaxKernel.Global

/-- Preserve specific limitations of the 2026 model where its year plan dropped base diagnostics. -/
def withDiagnostics26 (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
    m.unsupported args g ++
    (if (g.entity == .company && 0 < g.company.payroll) ||
        (g.entity != .company && g.household.adults.any (fun a => 0 < a.wages))
      then CvGlobal.socialNotes g else []) ++
    ((CvGlobal.tariff.unknown g).map fun s =>
      s.replace "Customs import duty (applied tariff, WTO IDB 2025)" "customs import duty") ++
    (if g.consumption.isEmpty then [] else
      ["VAT: exemptions and reduced rates for particular goods or suppliers require further conditions and are not fully modelled"]) }

/-- Household income records not routed by this model need an explicit limitation. -/
def withIncomeRecordNotes (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
    m.unsupported args g ++
    (if g.entity == .company then [] else
      ([IncomeKind.wages, .selfEmployment, .pension, .royalty, .services].filter
        (fun k => g.incomes.any (fun i => i.kind == k && i.amount != 0))).map
        (fun k => s!"IRPS: {k.name} income record is not computed; tax and contribution treatment requires further facts")) }

/-- Foreign capital and rent records require a separate income and credit calculation. -/
def withForeignRecordScope (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      if g.entity == .company then m.route g else
        m.route { g with incomes := g.incomes.filter fun i =>
          !i.foreign || !([IncomeKind.interest, .dividend, .rent].contains i.kind) },
    unsupported := fun args g =>
      m.unsupported args g ++
      (if g.entity == .company then [] else
        (if g.incomes.any (fun i => i.foreign && i.amount != 0 &&
            ([IncomeKind.interest, .dividend, .rent].contains i.kind)) then
          ["IRPS: foreign interest, dividend or rent records are not computed; source and credit treatment require further facts"] else []) ++
        (if g.incomes.any (fun i => !i.foreign && i.amount != 0 && i.withheld != 0 &&
            ([IncomeKind.interest, .dividend, .rent].contains i.kind)) then
          ["IRPS: tax withheld on interest, dividend or rent records is not credited; treatment requires further facts"] else [])) }

/-- The municipal fire levy is not computed and its current conditions remain to be read. -/
def withFireNotice (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
    let prior := m.unsupported args g
    if g.entity != .company then prior else
      let note := "IRPC: municipal fire-services levy is not computed; current basis, rate and eligibility require verification"
      let mapped := prior.map fun s =>
        if s.startsWith "IRPC: the 2 % fire-brigade surcharge" then note else s
      if mapped.contains note then mapped else mapped ++ [note] }

def diagnosed : DatedModel :=
  { CvGlobal.MF.dated with
    base := withFireNotice (withForeignRecordScope (withIncomeRecordNotes CvGlobal.MF.dated.base)),
    years := CvGlobal.MF.dated.years.map fun m =>
      withFireNotice (withForeignRecordScope (withIncomeRecordNotes (if (toString m.year) == "2026" then withDiagnostics26 m else m))) }

def dated : DatedModel :=
  { diagnosed with base := withLocalAlcohol2025 diagnosed.base }

def line (args : List String) (lawDate : Option String) (text : String) : String :=
  let original := diagnosed
  match Json.parse text with
  | .error _ => yearsLine original.base original.forYear args lawDate text
  | .ok j =>
    match parseGlobal j with
    | .error _ => yearsLine original.base original.forYear args lawDate text
    | .ok g =>
      let w := lineWhen lawDate g
      let selected := if w.year == 2025 && w.eventYear == 2025 && localAlcoholPresent2025 g
        then dated else original
      yearsLine selected.base selected.forYear args lawDate text

partial def loop (args : List String) (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let text ← h.getLine
  if text.isEmpty then return
  let text := text.trimAscii.toString
  if !text.isEmpty then o.putStrLn (TaxKernel.Global.withUnknownInputs text (guardLine lawDate (line args lawDate) (TaxKernel.Global.aliasLine text)))
  loop args lawDate h o

def run (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← datedMain legacyMain diagnosed args
  let o ← IO.getStdout
  loop rest lawDate (← IO.getStdin) o
  o.flush
  return 0
end CvGlobal.LocalConsumption

def main (args : List String) : IO UInt32 :=
  if args.contains "--global" then CvGlobal.LocalConsumption.run args else legacyMain args
