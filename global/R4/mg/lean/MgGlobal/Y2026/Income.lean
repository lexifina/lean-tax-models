import MgGlobal.Model

/-! Selected resident ordinary income rules from the DGI CDI-LFI2026.
Raw mgOrdinaryIncome.rent / selfEmployment[i] supplies the taxpayer facts.
IR uses stated taxableIncome, turnover, activity and established status.
IS uses stated closedExerciseBase/year, certified minimum and eligible costs.
Absent classification facts retain the captured 2025 calculation explicitly.
Regional IS minima, exceptional categories and elections are not inferred. -/
namespace MgGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def ordinaryObj (o : Json) (k : String) : Json :=
  match o.getObjVal? k with | .ok x => x | _ => .null
def ordinaryBool (o : Json) (k : String) : Bool :=
  match o.getObjVal? k with | .ok (.bool x) => x | _ => false
def ordinaryString (o : Json) (k : String) : String :=
  match o.getObjVal? k with | .ok (.str x) => x | _ => ""
def ordinaryInt? (o : Json) (k : String) : Option Int :=
  (o.getObjValAs? Int k).toOption
def ordinaryPct (bp b : Int) : Int := divR .down (pos b * bp) BP

def ordinaryEvidence26 : String :=
  "DGI CDI-LFI2026 pp12-15/20-24/34-36 read: arts01.01.02/05/13/14 IR eligibility,20%, base down to MGA1000, established ordinary minimum; arts01.02.02/04/05/05bis IS scope, prior closed-exercise base,5% or certified first-exercise3%, base down to MGA10000, eligible2% cost reduction with3% gross-turnover floor. Signed MEF LFR2026 income amendments read: no selected rate replacement identified. Stated taxable base/turnover/certified eligibility/minimum facts; exceptional categories, reliefs, split ownership, foreign sources and subsequent regional instruments not inferred."

def ordinaryMinimum? (o : Json) (turnover : Int) : Option Int :=
  match ordinaryString o "activity" with
  | "ordinary" => some (1000000 + ordinaryPct 100 turnover)
  | "agriIndustryTourism" => some (500000 + ordinaryPct 100 turnover)
  | "petroleum" => some (1000000 + ordinaryPct 70 turnover)
  | "fuelRetail" => some (ordinaryPct 10 turnover)
  | "transport" =>
      if ordinaryBool o "minimumVerified" then
        (ordinaryInt? o "minimumTax").filter (fun x => x >= 0) else none
  | _ => none

def selectedOrdinary26? (args : List String) (o : Json) : Option (Int × Int × Bool) :=
  if args.contains "--non-resident" || args.contains "--mg-ordinary-aggregation-uncomputed"
      || !ordinaryBool o "ordinaryScopeVerified" then none else do
    let turnover <- ordinaryInt? o "turnover"
    if turnover < 0 then none else do
      let real := ordinaryBool o "realRegimeEffective"
      let irOption := ordinaryBool o "irOptionEffective"
      match ordinaryString o "regime" with
      | "IR" =>
          if !(turnover >= 400000000 || real || (turnover >= 200000000 && irOption))
              || !ordinaryBool o "establishedAtJanuary1" then none else do
            let taxable <- ordinaryInt? o "taxableIncome"
            let minimum <- ordinaryMinimum? o turnover
            let base := toMultiple .down 1000 (pos taxable)
            some (base, max minimum (ordinaryPct 2000 base), false)
      | "IS" =>
          if turnover >= 400000000 || real || irOption
              || !ordinaryBool o "independentActivity"
              || !ordinaryBool o "minimumVerified" then none else do
            let rawBase <- ordinaryInt? o "closedExerciseBase"
            let baseYear <- ordinaryInt? o "closedExerciseYear"
            let minimum <- ordinaryInt? o "minimumTax"
            if rawBase < 0 || minimum < 0 || baseYear != 2025 then none else do
              let three := ordinaryBool o "firstExercise3Verified"
              let allowance := (ordinaryInt? o "certifiedAllowance").getD 0
              let costs := (ordinaryInt? o "certifiedCosts").getD 0
              if allowance < 0 || allowance > min 10000000 (rawBase / 2)
                  || (allowance > 0 && (!ordinaryBool o "allowanceVerified" || three))
                  || costs < 0 || (costs > 0 && !ordinaryBool o "costsVerified") then none else do
                let base := toMultiple .down 10000 (rawBase - allowance)
                let calculated := ordinaryPct (if three then 300 else 500) base - ordinaryPct 200 costs
                some (base, max minimum (max (ordinaryPct 300 rawBase) calculated), true)
      | _ => none

def ordinaryCharge26 (args : List String) (o : Json) (amount : Int)
    (rent : Bool) (event : String) : List Charge :=
  let label := if rent then "revenus fonciers" else "revenus professionnels"
  match selectedOrdinary26? args o with
  | some (base, tax, isSynthetic) =>
      [charge .pit
        ((if isSynthetic then "Impôt synthétique (" else "Impôt sur les revenus (") ++ label ++ ")")
        base id (fun _ => tax) (event := event) (statute := ordinaryEvidence26)]
  | none =>
      if amount <= 0 then [] else
      [charge .pit ("Impôt sur les revenus (" ++ label ++ ")") amount pos
        (fun b => ordinaryPct 2000 b) (event := event)
        (statute := "carried forward, 2026 unverified: exact2025 ordinary-income adapter retained because IR/IS scope, taxable income/turnover, effective election, established status, mixed-head taxpayer aggregation or certified IS minimum/base-year facts are absent, inconsistent or uncomputed. Read CDI2026 does not support treating all gross rent or professional income as unconditional20%; selected primary rules require separate taxpayer facts.")]

def ordinaryCharges26 (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let facts := ordinaryObj g.raw "mgOrdinaryIncome"
  let rent := g.household.rentalIncome + isum ((g.incomes.filter (fun z => z.kind == .rent)).map (fun z => z.amount))
  let rentFacts := ordinaryObj facts "rent"
  let selfFacts := arrField facts "selfEmployment"
  let hasRent := rent > 0 || ordinaryString rentFacts "regime" != ""
  let hasSelf := g.household.adults.zipIdx.any (fun (a,i) =>
    a.selfEmployment > 0 || ordinaryString (selfFacts.getD i .null) "regime" != "")
  let scopedArgs := if hasRent && hasSelf then args ++ ["--mg-ordinary-aggregation-uncomputed"] else args
  ordinaryCharge26 scopedArgs rentFacts rent true "household rent"
  ++ (g.household.adults.zipIdx.flatMap fun (a,i) =>
      ordinaryCharge26 scopedArgs (selfFacts.getD i .null)
        (pos a.selfEmployment) false s!"adult {i + 1}")

def ordinaryComparisonNotes26 (g : CanonGlobal) : List String :=
  let facts := ordinaryObj g.raw "mgOrdinaryIncome"
  let active := ordinaryString (ordinaryObj facts "rent") "regime" != ""
    || g.household.adults.zipIdx.any (fun (_,i) =>
      ordinaryString ((arrField facts "selfEmployment").getD i .null) "regime" != "")
  if active then
    ["Comparison qualification: read DGI CDI-LFI2025 also has general IR20% and IS5% with rounding/minima. The captured2025 adapter ignores declared ordinary regime/base facts and applies20% to gross amounts. Cross-key deltas require an independently corrected2025 legal reference. LFI2026 introduces selectedfirst-exercise3%, whose comparison also requires matching eligibility/base facts. RegionalISminimum instruments remain unread; declared certified minima are input facts."]
  else []

end MgGlobal.Y2026
