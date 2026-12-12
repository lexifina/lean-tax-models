import MgGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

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

/-- CDI arts. 01.02.02 I, 01.02.04, 01.02.05 (LFI 2025 and LFI 2026 editions): an individual with an independent
activity « lorsque leur chiffre d'affaires annuel, revenu brut ou gain reçu, est inférieur à Ar 400 000 000 » is under
the impôt synthétique: 5 % of the turnover or gross income, the base « arrondie à la dizaine de milliers d'Ariary
inférieur ». This is the regime of a line that states no regime facts (no IR option, no réel): the stated amount is
taken as the gross receipts of the closed year. The regulatory minima (proposed by the regional directorates) are not
an input and are not applied. At or above the threshold the ordinary IR of 20 % applies. -/
def defaultOrdinary (label : String) (amount : Int) (event : String) (irStatute : String) : List Charge :=
  if amount <= 0 then [] else
  if amount < 400000000 then
    [charge .pit ("Impôt synthétique (" ++ label ++ ")") amount (fun b => toMultiple .down 10000 (pos b))
      (fun b => ordinaryPct 500 b) (event := event)
      (statute := "CDI arts. 01.02.02 I (independent activity, gross receipts below Ar 400 000 000), 01.02.04, 01.02.05: 5 % of the gross receipts rounded down to Ar 10 000; regulatory minimum not an input")]
  else
    [charge .pit ("Impôt sur les revenus (" ++ label ++ ")") amount pos
      (fun b => ordinaryPct 2000 b) (event := event) (statute := irStatute)]

def ordinaryCharge26 (args : List String) (o : Json) (amount : Int)
    (rent : Bool) (event : String) : List Charge :=
  let label := if rent then "revenus fonciers" else "revenus professionnels"
  match selectedOrdinary26? args o with
  | some (base, tax, isSynthetic) =>
      [charge .pit
        ((if isSynthetic then "Impôt synthétique (" else "Impôt sur les revenus (") ++ label ++ ")")
        base id (fun _ => tax) (event := event) (statute := ordinaryEvidence26)]
  | none => defaultOrdinary label amount event
      "carried forward, 2026 unverified: exact2025 ordinary-income adapter retained because IR/IS scope, taxable income/turnover, effective election, established status, mixed-head taxpayer aggregation or certified IS minimum/base-year facts are absent, inconsistent or uncomputed. Read CDI2026 does not support treating all gross rent or professional income as unconditional20%; selected primary rules require separate taxpayer facts."

def ordinaryCharge25 (args : List String) (facts : Json) (amount : Int)
    (rent : Bool) (event : String) : List Charge :=
  let label := if rent then "revenus fonciers" else "revenus professionnels"
  let name := "Impôt sur les revenus (" ++ label ++ ")"
  let regime := ordinaryString facts "regime"
  if regime == "" then defaultOrdinary label amount event "CGI art. 01.01.01, 01.01.14 (IR, 20 %)"
  else
    if regime != "IR" || ordinaryString facts "activity" != "ordinary" ||
        args.contains "--non-resident" || !ordinaryBool facts "ordinaryScopeVerified" ||
        !ordinaryBool facts "establishedAtJanuary1" then [] else
    match ordinaryInt? facts "turnover", ordinaryInt? facts "taxableIncome" with
    | some turnover, some taxable =>
        if turnover < 0 || !(turnover >= 400000000 || ordinaryBool facts "realRegimeEffective") then [] else
        let rounded := toMultiple .down 1000 (pos taxable)
        let minimum := 1000000 + ordinaryPct 100 turnover
        [charge .pit name taxable (fun _ => rounded) (fun base => max minimum (ordinaryPct 2000 base))
          (event := event)
          (statute := "DGI CDI-LFI2025 arts. 01.01.02, 01.01.05, 01.01.13 and 01.01.14 I A: established ordinary resident IR, 20% on stated taxable profit rounded down to MGA 1,000, with MGA 1,000,000 plus 1% of annual turnover excluding VAT as the minimum. Mandatory IR from MGA 400,000,000 or effective real-regime option. Special categories, credits and mixed-head aggregation not inferred.")]
    | _, _ => []

def ordinaryChargesWith (chargeHead : List String → Json → Int → Bool → String → List Charge)
    (skipDeclaredMix : Bool) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let facts := ordinaryObj g.raw "mgOrdinaryIncome"
  let rent := g.household.rentalIncome + isum ((g.incomes.filter (fun z => z.kind == .rent)).map (fun z => z.amount))
  let rentFacts := ordinaryObj facts "rent"
  let selfFacts := TaxKernel.K.«selfEmployment@list».arr facts
  let declaredRent := ordinaryString rentFacts "regime" != ""
  let declaredSelf := g.household.adults.zipIdx.any (fun (_, index) =>
    ordinaryString (selfFacts.getD index .null) "regime" != "")
  let hasRent := rent > 0 || declaredRent
  let hasSelf := g.household.adults.zipIdx.any (fun (a,i) =>
    a.selfEmployment > 0 || ordinaryString (selfFacts.getD i .null) "regime" != "")
  if skipDeclaredMix && hasRent && hasSelf && (declaredRent || declaredSelf) then [] else
  let scopedArgs := if hasRent && hasSelf then args ++ ["--mg-ordinary-aggregation-uncomputed"] else args
  chargeHead scopedArgs rentFacts rent true "household rent"
  ++ (g.household.adults.zipIdx.flatMap fun (a,i) =>
      chargeHead scopedArgs (selfFacts.getD i .null)
        (pos a.selfEmployment) false s!"adult {i + 1}")

def ordinaryCharges25 (args : List String) (g : CanonGlobal) : List Charge :=
  let nonresident := g.household.adults.zipIdx.any (fun (_, index) => (adultNationality g index).resident == some false)
  ordinaryChargesWith ordinaryCharge25 true (if nonresident then args ++ ["--non-resident"] else args) g

def ordinaryCharges26 : List String → CanonGlobal → List Charge :=
  ordinaryChargesWith ordinaryCharge26 false

def declaresOrdinaryRegime (g : CanonGlobal) : Bool :=
  let facts := ordinaryObj g.raw "mgOrdinaryIncome"
  ordinaryString (ordinaryObj facts "rent") "regime" != ""
    || g.household.adults.zipIdx.any (fun (_,i) =>
      ordinaryString ((TaxKernel.K.«selfEmployment@list».arr facts).getD i .null) "regime" != "")

def ordinaryNotes25 (g : CanonGlobal) : List String :=
  if declaresOrdinaryRegime g then
    ["CDI-LFI2025 arts. 01.01.02, 01.01.13–14: declared established resident ordinary IR only. Declared IS, out-of-scope activities, incomplete eligibility/valuation facts and mixed income-head aggregation are not computed."]
  else []

def ordinaryComparisonNotes26 (g : CanonGlobal) : List String :=
  if declaresOrdinaryRegime g then
    ["Comparison qualification: established ordinary IR uses each year's declared facts and CDI. The separate 2026 IR-only option and selected IS rules do not establish 2025 eligibility or IS amounts. Mixed-head aggregation, unverified regional minima and exceptional categories are not inferred."]
  else []

end MgGlobal.Y2026
