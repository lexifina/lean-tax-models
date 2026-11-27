import LuGlobal.Model
import LuGlobal.CxxConcepts
import LuGlobal.Y2026.Model
import LuGlobal.CxeConcepts
import LuGlobal.MF
import LuGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): LuGlobal.MF.dated wraps LuGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (LuGlobal.HouseholdConcepts.dated (LuGlobal.CxxConcepts.wrap (LuGlobal.CxeConcepts.wrapD LuGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- Additional income records are distinct from legacy adult aggregates (kernel Income contract).
LIR10/14/91/95/96, official2025/2026: categories, net bases and conditional exemptions require
record-aware PIT, social and family routing; source packet EARNED_RECORD_SOURCE_REVIEW.json. -/
def earnedRecordCoverageNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  if g.entity != .company && (g.year == 2025 || g.year == 2026) &&
      g.incomes.any (fun i => i.amount != 0 &&
        (i.kind == .wages || i.kind == .selfEmployment || i.kind == .pension)) then
    ["1100/2100 incomplete: additional wages, self-employment or pension income records are not computed; statutory category, net base, relief, social-affiliation and foreign-tax conditions require record-aware PIT, social and family routing"]
  else []

/-- `luglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LuGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ earnedRecordCoverageNotes g ++
      -- The2026 YearPlan drops Wealth.unsupported; preserve transfer scope and convention notices.
      (if g.year == 2026 && !g.transfers.isEmpty then LuGlobal.Wealth.unsupported args g else []) ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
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
      ["4200 Impôt sur la fortune des collectivités: not modelled (incomplete: taxable valuation, entity exemptions, key date and minimum/reserve rules); Loi23decembre2005 art.11 repeals individual wealth tax only, effective2006 art.13; ACD I.Fort.56 du12mai2026, VStG §§8/8a, applies2025 onward"] }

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
    o.putStrLn (TaxKernel.Global.guardLine lawDate (wealthScopedLine dm args lawDate) t)
  wealthScopedLoop dm args lawDate h o

def main (args : List String) : IO UInt32 := do
  let dm := datedBusinessDisposalCoverage (LuGlobal.HouseholdConcepts.dated (LuGlobal.CxxConcepts.wrap (LuGlobal.CxeConcepts.wrapD LuGlobal.MF.dated)))
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if !args.contains "--global" || rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.datedMain legacyMain dm args
  let o ← IO.getStdout
  wealthScopedLoop dm rest lawDate (← IO.getStdin) o
  o.flush
  return 0
