import MhGlobal.HealthFund
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.SoleTrade
open Lean TaxKernel TaxKernel.Global

structure Receipts where
  annual : Int
  quarters : Option (List Int)

def amount (record : Json) (key : String) : Except String Int := do
  let value ← ((← record.getObjVal? key).getInt?)
  if value < 0 then throw "amount or count is negative" else pure value

def receipts (record accounts : Json) : Except String Receipts := do
  let labels := ["q1", "q2", "q3", "q4"]
  let reported ← if (record.getObjVal? TaxKernel.K.«businessRevenue».name).isOk then
    some <$> amount record "businessRevenue" else pure none
  if labels.any (fun key => (accounts.getObjVal? key).isOk) then
    let quarters ← labels.mapM (amount accounts)
    let total := sumInts quarters
    if reported.any (· != total) then throw "quarter receipts and the annual receipts differ"
    return ⟨total, some quarters⟩
  match reported with
  | some total => return ⟨total, none⟩
  | none => throw "four quarter receipts or annual gross business receipts required"

def coveredUnits (facts : Receipts) (cap : Int) : Option Int :=
  match facts.quarters with
  | some quarters => some (sumInts (quarters.map fun gross => min (3 * gross) (4 * cap)))
  | none => if 3 * facts.annual ≤ 4 * cap then some (3 * facts.annual) else none

/-- 49 MIRC ch. 1 s. 103 (k): covered earnings "ten thousand dollars (US$10,000)" a quarter. -/
def retirementQuarterCap : Int := 10000
/-- 49 MIRC ch. 1 ss. 129 (1)(d), 130 (d): 8 % worker + 8 % employer, both paid by the self-employed worker. -/
def retirementPct : Int := 16
/-- 7 MIRC ch. 2 s. 202 (h): "maximum of five thousand dollars (US$5,000)" a quarter. -/
def healthQuarterCap : Int := 5000
/-- 7 MIRC ch. 2 ss. 216 (1), 217 (1): "three and one half per cent" each, both paid by the self-employed worker. -/
def healthPct : Int := 7

def fund (facts : Receipts) (cap pct : Int) (label event statute : String) : List Charge × List String :=
  match coveredUnits facts cap with
  | none => ([], [s!"Sole trade, {event}: {label} requires quarterly receipts because the quarterly ceiling could bind."])
  | some units =>
    if facts.annual == 0 then ([], []) else
    ([charge .sscSelf label facts.annual (fun _ => units / 4) (fun _ => units * pct / 400)
      (event := event) (level := .social) (statute := statute)], [])

def assessment (g : CanonGlobal) (adult : Adult) (index : Nat) : List Charge × List String := Id.run do
  let record := adultJson g index
  let event := s!"adult {index + 1}"
  let unpriced := fun (reason : String) => ([], [s!"Sole trade, {event}: {reason}"])
  let .ok accounts := record.getObjVal? TaxKernel.K.«soleTradeAccounts».name | return ([], [])
  if (TaxKernel.K.«workCountry».str accounts).toUpper != "MH" then
    return unpriced "the location of the individual's work in the Republic is not established; off-island activity is not computed."
  if (amount accounts "workers").toOption != some 0 then
    return unpriced "a zero count of other workers is not established; the rules using actual wages or the highest-paid worker are not computed."
  if adult.wages != 0 || g.incomes.any (fun item => item.person == index && item.amount != 0 &&
      (item.kind == .wages || item.kind == .selfEmployment)) then
    return unpriced "concurrent employment or separately reported trade income requires quarterly coverage and attribution; no additional base inferred."
  let .ok facts := receipts record accounts | return unpriced "four nonnegative whole-dollar quarterly gross receipts or consistent annual businessRevenue required; net income is not receipts."
  let retirement := if (accounts.getObjVal? TaxKernel.K.«retirementExcluded».name).isOk && (jsonBool? accounts "retirementExcluded").isNone then
      unpriced "retirement exclusion status unreadable."
    else if TaxKernel.K.«retirementExcluded».bool accounts then ([], []) else
      fund facts retirementQuarterCap retirementPct "Sole-trader retirement contributions" event "49 MIRC ch. 1 §§103(k),(kk),104,129(1)(d),130(d): 75% of gross receipts by quarter; both 8% shares borne by the owner"
  let health := match HealthFund.coverage record with
    | .ordinary => fund facts healthQuarterCap healthPct "Sole-trader Health Fund contributions" event "7 MIRC ch. 2 §§202(h),(gg),(kk),204,216,217: 75% of gross receipts by quarter; both 3.5% shares borne by the owner"
    | .excluded => ([], [])
    | .unknown reason => unpriced ("Health Fund: " ++ reason)
  return (retirement.1 ++ health.1, retirement.2 ++ health.2)

def outcomes (g : CanonGlobal) :=
  if g.entity != .household then [] else g.household.adults.zipIdx.map (fun (adult, index) => assessment g adult index)

def family25 : Family :=
  { name := "Sole-trader social contributions", covers := [.sscSelf],
    run := fun _ g _ => (outcomes g).flatMap Prod.fst }

def notes25 (g : CanonGlobal) := (outcomes g).flatMap Prod.snd
def family26 := family25
def notes26 := notes25

def wageHealthNotes (g : CanonGlobal) :=
  let records := g.household.adults.zipIdx.filter fun (_, index) => ((adultJson g index).getObjVal? TaxKernel.K.«soleTradeAccounts».name).isOk
  let superseded := records.map fun (_, index) => s!"Health Fund, adult {index + 1}: self-employed quarterly gross receipts or highest-paid worker's earnings not established"
  (HealthFund.notes25 g).filter fun note => !superseded.contains note

end MhGlobal.SoleTrade
