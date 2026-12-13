import PlGlobal.CompanyCarFacts
import PlGlobal.Shared.ComponentProjection
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Explicit car facts (`adult.companyCar`) projected into PIT (1100), employee social and health
contributions (2100), and employer social contributions (2200) via `ComponentProjection`, while
preserving exact statutory valuation metadata and strict byte-identity on all lines without `adult.companyCar`. -/
namespace PlGlobal.CompanyCarRun
open Lean TaxKernel TaxKernel.Global
open PlGlobal.CompanyCarFacts

/-- Tag the pre-existing unscoped payroll/accident note only inside ComponentProjection's internal check,
leaving the model's emitted `unsupported` list completely unchanged. -/
def scopeSocialNote (s : String) : String :=
  if s.startsWith "ubezpieczenie wypadkowe" then "3000 " ++ s else s

/-- PIT art. 12 ust. 1, 2a and SUS art. 18 ust. 1 (Dz.U. 2025 poz. 163, 350):
the assessed car benefit enters employment revenue and its contribution base. The 2025
notes below describe unchanged payroll defaults, not uncertainty in the car amount.
They remain in the emitted unsupported list; this filter applies only to the
incremental component comparison against the same defaults. -/
def baselineNoteForProjection (s : String) : Bool :=
  s.startsWith "FEP not modelled" || s.startsWith "2025 accident insurance:" ||
    s.startsWith "2025 FP1% and FS1.45%"

def cleanForProjection (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      ((m.unsupported args g).filter (fun s => !baselineNoteForProjection s)).map scopeSocialNote }

def groups (year : Int) : List ComponentProjection.Group :=
  [ { name := "Wykorzystywanie samochodu służbowego do celów prywatnych (PIT)",
      statute := "ustawa o PIT art. 12 ust. 1, ust. 2a-2c (Dz.U. 2025 poz. 163; Dz.U. 2026 poz. 592); Ordynacja podatkowa art. 63 § 1",
      component := ⟨.pit, .entity, .central, none⟩,
      views := [carView year] },
    { name := "Wykorzystywanie samochodu służbowego do celów prywatnych (składki pracownika i zdrowotna)",
      statute := "ustawa o systemie ubezpieczeń społecznych art. 18 ust. 1, art. 4 pkt 9 (Dz.U. 2025 poz. 350); ustawa o świadczeniach opieki zdrowotnej art. 81 ust. 1",
      component := ⟨.sscEmployee, .entity, .social, none⟩,
      views := [carView year] },
    { name := "Wykorzystywanie samochodu służbowego do celów prywatnych (składki płatnika)",
      statute := "ustawa o systemie ubezpieczeń społecznych art. 18 ust. 1, art. 22 ust. 1 pkt 1-2, art. 16 ust. 1, 1b (Dz.U. 2025 poz. 350)",
      component := ⟨.sscEmployer, .employer, .social, none⟩,
      views := [carView year] } ]

def wrapYear (year : Int) (m : GlobalModel) : GlobalModel :=
  let mInner := cleanForProjection m
  let ps := groups year
  let extra : Family :=
    { name := "statutory component projections", covers := [],
      run := fun args g _ => (ComponentProjection.evaluate mInner ps args g).1 }
  { m with
    families := m.families ++ [extra]
    unsupported := fun args g => m.unsupported args g ++ (ComponentProjection.evaluate mInner ps args g).2 }

def wrapDated (d : DatedModel) : DatedModel :=
  { base := wrapYear 2025 d.base,
    years := d.years.map (fun m => wrapYear ((some (m.year : Int)).getD 2026) m) }

/-- PIT Act art. 12 ust. 1, 2a-2c (Dz.U. 2025 poz. 163; Dz.U. 2026 poz. 592),
SUS Act art. 18 ust. 1, art. 4 pkt 9 (Dz.U. 2025 poz. 350; Dz.U. 2026 poz. 199),
Health Act art. 81 ust. 1, art. 83 ust. 1, 2b (Dz.U. 2025 poz. 1461), and
Ordynacja podatkowa art. 63 § 1: project each valued `adult.companyCar` annual benefit
(rounded to whole PLN) directly into that adult's `wages` before evaluating the dated
model so PIT (1100), employee social/health (2100), employer social (2200), `pit.*`,
`taxes[]`, and `gross`/`net` all reflect the assessed benefit consistently. -/
def projectLine (year : Int) (j hh : Json) : String :=
  let revised := (TaxKernel.K.«adults».arr hh).map fun a =>
    let r := evaluate year a
    if r.state == .valued then
      let vZl := roundZl r.numerator
      let next := a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + vZl))
      if fullYearCarOnly a then next.setObjVal! TaxKernel.K.«plHealth83MonthlyCarOnly».name (.bool true) else next
    else a
  let hh' := hh.setObjVal! TaxKernel.K.«adults».name (.arr revised)
  Json.compress (if (j.getObjVal? TaxKernel.K.«household».name).isOk then j.setObjVal! TaxKernel.K.«household».name hh' else hh')

def valueLine (dm : DatedModel) (_dmProj : DatedModel) (args : List String) (lawDate : Option String)
    (line : String) : String :=
  let old := yearsLine dm.base dm.forYear args lawDate line
  match Json.parse line with
  | .error _ => old
  | .ok j => match parseGlobal j with
    | .error _ => old
    | .ok g =>
      let year : Int := (lineWhen lawDate g).year
      let hh := if (j.getObjVal? TaxKernel.K.«household».name).isOk then j.getObjValD TaxKernel.K.«household».name else j
      let results := ((TaxKernel.K.«adults».arr hh).toList.zipIdx).map
        (fun (a, i) => (i, evaluate year a))
      if results.all (fun (_, r) => r.state == .absent) then old else
      let invalid := results.any (fun (_, r) => r.state == .invalid)
      let unknown := g.entity == .company || results.any (fun (_, r) => r.state == .unknown)
      let vals := results.filterMap fun (i, r) =>
        if r.state == .absent then none
        else some ((r.json.setObjVal! TaxKernel.K.«adultIndex».name (toJson i)).setObjVal! TaxKernel.K.«component».name
          (toJson "employmentCarValue"))
      if invalid || unknown then
        Json.compress (Json.mkObj [
          ("id", toJson g.id), ("country", toJson "PL"), ("currency", toJson "PLN"),
          ("year", toJson year), ("companyCarValues", toJson vals),
          ("validation", toJson (if invalid then "invalid" else "incomplete")),
          ("valuationEligibility", toJson (if invalid then "rejected" else "unknown")),
          ("taxStatus", toJson (if invalid then "invalidInput" else "notModelled")),
          ("error", toJson (if invalid then "invalid adult.companyCar facts; nothing taxed"
            else "adult.companyCar required statutory facts or dated scope unresolved")),
          ("unsupported", toJson ([
            "1100 grade C: explicit car valuation requires complete valid statutory facts in 2025-2026",
            "2100 grade C: explicit car valuation requires complete valid statutory facts in 2025-2026",
            "2200 grade C: explicit car valuation requires complete valid statutory facts in 2025-2026"]
            ++ if g.entity == .company then ["employment car valuation: company entity scope unresolved"] else []))])
      else
        let projected := yearsLine dm.base dm.forYear args lawDate (projectLine year j hh)
        match Json.parse projected with
        | .error _ => projected
        | .ok outJ =>
          if (outJ.getObjVal? TaxKernel.K.«error».name).isOk then projected
          else
            Json.compress (((outJ.setObjVal! TaxKernel.K.«companyCarValues».name (toJson vals)).setObjVal!
              TaxKernel.K.«validation».name (toJson "valid")).setObjVal! TaxKernel.K.«valuationEligibility».name (toJson "accepted"))

partial def loop (dm dmProj : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then o.putStrLn (TaxKernel.Global.withUnknownInputs t (guardLineOn (← TaxKernel.Global.CrossBorder.switchIO) lawDate (valueLine dm dmProj args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t))))
  loop dm dmProj args lawDate h o

def main (legacy : List String → IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return ← legacy args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← yearsRun dm.base dm.forYear args
  let dmProj := wrapDated dm
  let o ← IO.getStdout
  loop dm dmProj rest lawDate (← IO.getStdin) o
  o.flush
  return 0

end PlGlobal.CompanyCarRun
