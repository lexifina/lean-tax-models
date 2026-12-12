import MlGlobal.Corporate
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MlGlobal.MineProfit
open TaxKernel TaxKernel.Global

def dayKey? (value : Lean.Json) : Option Nat := do
  let text ← value.getStr?.toOption
  let (year, month, day) ← isoYmd? text
  if year == 0 || (text.splitOn "-").map String.length != [4, 2, 2] then none
  else some (year * 10000 + month * 100 + day)

def reduced (input : CanonGlobal) : Except String Bool := do
  if input.entity != .company then return false
  let firm := (TaxKernel.K.«company».propVal input.raw).getD Lean.Json.null
  let sectors := (companySectors input).getD []
  let some permit := TaxKernel.K.«miningPermit».propVal firm | do
    if sectors.contains "mining" then throw "holder, operating title and governing code not specified"
    return false
  let kind := TaxKernel.K.«kind».str permit
  if kind == "none" then return false
  if !sectors.isEmpty && sectors != ["mining"] then throw "project profit and turnover not isolated from other activities"
  if TaxKernel.K.«governingCode».str permit != "2023-040" then throw "governing mining law not established as Loi 2023-040"
  if kind == "industrialQuarry" then return false
  if !["largeMine", "smallMine"].contains kind then throw "not a covered large- or small-mine operating title; applicable profit regime unresolved"
  let year := ((TaxKernel.K.«year».propVal input.raw).bind fun value => value.getNat?.toOption).getD input.year
  let (start, finish) ← match TaxKernel.K.«profitPeriodStart».propVal firm, TaxKernel.K.«profitPeriodEnd».propVal firm with
    | none, none => pure (year * 10000 + 101, year * 10000 + 1231)
    | some first, some last => do
      let some lower := dayKey? first | throw "invalid profit period start"
      let some upper := dayKey? last | throw "invalid profit period end"
      if lower / 10000 != year || upper / 10000 != year || lower > upper then throw "profit period outside the stated profit year or reversed"
      pure (lower, upper)
    | _, _ => throw "both profit period boundaries are required"
  let some heldFrom := (TaxKernel.K.«heldFrom».propVal permit).bind dayKey? | throw "missing or invalid start of title holding"
  let some heldThrough := (TaxKernel.K.«heldThrough».propVal permit).bind dayKey? | throw "missing or invalid end of title holding"
  if heldFrom < 20230901 then throw "holding under the stated code predates its published text; title transition unresolved"
  if heldFrom > start || heldThrough < finish then throw "current holder does not cover the entire reported profit period"
  let some production := (TaxKernel.K.«firstCommercialProduction».propVal permit).bind dayKey? | throw "missing or invalid notified first commercial production date"
  if start < production then throw "profit before or spanning first commercial production not separately valued"
  let anniversary := production + 30000
  if finish < anniversary then return true
  if start < anniversary then throw "profit spanning the third anniversary not separately valued"
  if TaxKernel.K.«extensionStatus».str permit == "noQualifyingEvent" then return false
  throw "additional two-year period not determined from the qualifying event and its fiscal year"

def statute : String := "Loi n°2023-040, Code minier, arts. 1(16), 138–139, 218: titulaire d’un permis d’exploitation de grande ou petite mine, 25 % pendant trois ans à compter de la première production commerciale; bénéfice imposable déterminé selon le CGI."

def family : Family :=
  { corporate with run := fun args input pit =>
      match reduced input with
      | .ok false => corporate.run args input pit
      | .error _ => whtR.charges input.company
      | .ok true => [R4.citCharge { citR with sched := Schedule.flat 2500 } minT input.company statute (step := 1000)] ++ whtR.charges input.company }

def notes (input : CanonGlobal) : List String :=
  match reduced input with
  | .error reason => ["Code minier, arts. 53, 138–139 et 218: company profit tax not computed: " ++ reason]
  | .ok _ => []

end MlGlobal.MineProfit
