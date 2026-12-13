import LuGlobal.BondDiscount
import LuGlobal.Model
import LuGlobal.CxxConcepts
import LuGlobal.Y2026.Model
import LuGlobal.CxeConcepts
import LuGlobal.MF
import LuGlobal.HouseholdConcepts
import LuGlobal.OwnerLoans
-- statutory corrections (cover/MF): LuGlobal.MF.dated wraps LuGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (LuGlobal.HouseholdConcepts.dated (LuGlobal.CxxConcepts.wrap (LuGlobal.CxeConcepts.wrapD LuGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- Additional income records are distinct from legacy adult aggregates (kernel Income contract).
LIR10/14/91/95/96, official2025/2026: categories, net bases and conditional exemptions require
record-aware PIT, social and family routing; source packet EARNED_RECORD_SOURCE_REVIEW.json. -/
def earnedRecordCoverageNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  if g.entity != .company && (g.year == 2025 || g.year == 2026) &&
      g.incomes.any (fun i => i.amount != 0 &&
        (i.kind == .wages || i.kind == .selfEmployment || i.kind == .pension)) then
    ["1100/2100 grade C: additional wages, self-employment or pension income records are not computed; statutory category, net base, relief, social-affiliation and foreign-tax conditions require record-aware PIT, social and family routing"]
  else []

/-- `luglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LuGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ earnedRecordCoverageNotes g ++
      -- The2026 YearPlan drops Wealth.unsupported; preserve transfer scope and convention notices.
      (if g.year == 2026 && !g.transfers.isEmpty then LuGlobal.Wealth.unsupported args g else []) ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/-- The 2005 law repeals individual wealth tax only (art.11, effective2006 art.13).
Official source, both-year scope and source hashes: owners/LU/WEALTH_ENTITY_SCOPE_SOURCE_REVIEW.json.
Corporate valuation, exemptions and minimum/reserve rules remain uncomputed. -/
def corporateWealthCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with
    absent := m.absent.filter (fun a => a.oecd != .wealth),
    unsupported := fun args g => m.unsupported args g ++
      ["4200 Impôt sur la fortune des collectivités: not modelled (grade C: taxable valuation, entity exemptions, key date and minimum/reserve rules); Loi23decembre2005 art.11 repeals individual wealth tax only, effective2006 art.13; ACD I.Fort.56 du12mai2026, VStG §§8/8a, applies2025 onward"] }

/-- Select entity scope before passing the original input through the shared year/date dispatcher. -/
def wealthScopedDated (dm : TaxKernel.Global.DatedModel) (line : String) : TaxKernel.Global.DatedModel :=
  match Lean.Json.parse line >>= TaxKernel.Global.parseGlobal with
  | .ok g => if g.entity == .company then
      { base := corporateWealthCoverage dm.base, years := dm.years.map corporateWealthCoverage }
    else dm
  | .error _ => dm

def wealthScopedLine (dm : TaxKernel.Global.DatedModel) (args : List String) (lawDate : Option String)
    (line : String) : String :=
  let entityModel := wealthScopedDated dm line
  TaxKernel.Global.yearsLine entityModel.base entityModel.forYear args lawDate line

partial def wealthScopedLoop (dm : TaxKernel.Global.DatedModel) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (TaxKernel.Global.guardLine lawDate (wealthScopedLine dm args lawDate) (← TaxKernel.Global.inputUseLine (TaxKernel.Global.aliasLine t))))
  wealthScopedLoop dm args lawDate h o

/-- National ordinary retail cigarettes: original Loi17decembre2010 art8(2)-(4),(9)
requires cumulative specific/advalorem components before the total minimum. Official Customs
1January/1July2026 both read:23.3914EUR/1000,48.14percent retail,152.80EUR/1000 minimum.
2025 already combines components. Source quotations/conditions/hashes:
owners/LU/CIGARETTE_2026_CUMULATIVE_SOURCE_20261127.json. Whole-EUR reporting remains approximate. -/
def cigaretteReportingCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with families := m.families.map fun f =>
      { f with run := fun args g prev =>
          let charges := f.run args g prev
          if g.year != 2026 || !(charges.any fun ch => ch.isId LuGlobal.ChargeIds.ExciseDutyOnCigarettes) then charges else
          let dues := (TaxKernel.Global.consumptionX g).flatMap fun (s, x) =>
            ((LuGlobal.Y2026.Excise.rules26.filter fun r => r.good == .cigarettes && r.appliesTo g.year s x)).map fun r =>
              let ordinary := TaxKernel.divR .down
                (s.quantity * r.perUnitNum * 10000 + TaxKernel.pos s.amount * r.adValoremBp * r.perUnitDen * 1000)
                (r.perUnitDen * 1000 * 10000)
              max ordinary (r.minimum s)
          let (_, out) := charges.foldl (fun (state : List Int × List TaxKernel.Global.Charge) ch =>
            if ch.isId LuGlobal.ChargeIds.ExciseDutyOnCigarettes then
              match state.1 with
              | d :: rest => (rest, { ch with gross := d + ch.credit, due := d, statute := "Loi17decembre2010 art8(2)-(4),(9); Customs tables1January/1July2026:23.3914EUR/1000 +48.14percent designated retail, minimum152.80EUR/1000; cumulative components before approximate whole-EUR reporting" } :: state.2)
              | [] => (state.1, ch :: state.2)
            else (state.1, ch :: state.2)) (dues, [])
          out.reverse } }

def datedCigaretteReporting (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := cigaretteReportingCoverage d.base, years := d.years.map cigaretteReportingCoverage }

def main (args : List String) : IO UInt32 := do
  let dm := LuGlobal.BondDiscount.dated <| datedCigaretteReporting <| datedBusinessDisposalCoverage (LuGlobal.OwnerLoans.wrapDated LuGlobal.OwnerLoans.params LuGlobal.OwnerLoans.params26 (LuGlobal.HouseholdConcepts.dated (LuGlobal.CxxConcepts.wrap (LuGlobal.CxeConcepts.wrapD LuGlobal.MF.dated))))
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if !args.contains "--global" || rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.datedMain legacyMain dm args
  let o ← IO.getStdout
  wealthScopedLoop dm rest lawDate (← IO.getStdin) o
  o.flush
  return 0

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 buying cigarettes (with petrol, spirits and wine),
dated in each half of 2026, for the typed cigarette-excise id read by `cigaretteReportingCoverage`. -/
private def d16Probe : List CanonGlobal :=
  ["\"year\":2025,\"date\":\"2025-03-15\"", "\"year\":2026,\"date\":\"2026-03-15\"", "\"year\":2026,\"date\":\"2026-09-15\"", "\"year\":2026"].filterMap fun y =>
    match (Lean.Json.parse s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"consumption\":[\{\"good\":\"cigarettes\",\"amount\":9000,\"quantity\":20000},\{\"good\":\"petrol\",\"amount\":800,\"quantity\":100000},\{\"good\":\"spirits\",\"amount\":800,\"quantity\":1000,\"abvBp\":4000},\{\"good\":\"wine\",\"amount\":800,\"quantity\":1000,\"abvBp\":1200}]}").bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := LuGlobal.OwnerLoans.wrapDated LuGlobal.OwnerLoans.params LuGlobal.OwnerLoans.params26 (LuGlobal.HouseholdConcepts.dated (LuGlobal.CxxConcepts.wrap (LuGlobal.CxeConcepts.wrapD LuGlobal.MF.dated)))
  let pre := datedBusinessDisposalCoverage inner
  let full := LuGlobal.BondDiscount.dated (datedCigaretteReporting pre)
  [LuGlobal.model, LuGlobal.Y2026.model, pre.base] ++ pre.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed cigarette-excise id selects the same charges as the former text test on every charge of every family of the base, 2026, pre-reporting (the families cigaretteReportingCoverage reads) and full models, and occurs in 2025 and 2026)
#guard d16Probe.length == 4 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun ch =>
    ch.isId LuGlobal.ChargeIds.ExciseDutyOnCigarettes == (ch.tax == "Excise duty on cigarettes")
#guard d16Probe.all fun g => (LuGlobal.Y2026.model.families ++ LuGlobal.model.families).any fun f =>
  (f.run [] g []).any (·.isId LuGlobal.ChargeIds.ExciseDutyOnCigarettes)

end L057D16
