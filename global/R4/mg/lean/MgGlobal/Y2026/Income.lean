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

/-! Exact-value pins (law: Loi 2025-021 (LFI 2026) `law/mg_lfi2026_loi2025-021_mef_20261127.txt` amending arts.
01.01.02, 01.02.02 I, 01.02.04, 01.02.05; CDI `law/mg_cdi_lfi2025_dgi_20261127.txt` arts. 01.01.14 I A, 01.02.05, 01.02.05 bis). -/
def irFacts (turnover : Int) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("ordinaryScopeVerified", Json.bool true), ("regime", Json.str "IR"), ("activity", Json.str "ordinary"), ("establishedAtJanuary1", Json.bool true),
    ("turnover", toJson turnover), ("taxableIncome", toJson (123456789 : Int))] ++ extra)
def isFacts (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("ordinaryScopeVerified", Json.bool true), ("regime", Json.str "IS"), ("independentActivity", Json.bool true), ("minimumVerified", Json.bool true),
    ("turnover", toJson (98765432 : Int)), ("closedExerciseBase", toJson (87654321 : Int)), ("closedExerciseYear", toJson (2025 : Int)),
    ("minimumTax", toJson (100000 : Int))] ++ extra)
-- provenance: statute (art. 01.01.02 «supérieur ou égal à Ar 400 000 000»; art. 01.01.14 I A 20 %, base down to Ar 1 000: 123 456 789 -> 123 456 000 × 20 % = 24 691 200 > 1 000 000 + 1 % × 400 000 000 = 5 000 000)
#guard selectedOrdinary26? [] (irFacts 400000000) == some (123456000, 24691200, false)
-- provenance: statute (art. 01.01.02: below Ar 400 000 000 without option or réel, not in the IR)
#guard selectedOrdinary26? [] (irFacts 399999999) == none
-- provenance: statute (art. 01.01.02 «supérieur ou égal à Ar 200 000 000, optant»: at 200 000 000 with the option, IR 24 691 200 > 1 000 000 + 2 000 000)
#guard selectedOrdinary26? [] (irFacts 200000000 [("irOptionEffective", Json.bool true)]) == some (123456000, 24691200, false)
-- provenance: statute (art. 01.01.02: Ar 199 999 999 with the option is below the option threshold)
#guard selectedOrdinary26? [] (irFacts 199999999 [("irOptionEffective", Json.bool true)]) == none
-- provenance: statute (art. 01.02.05 «5p.100», base «arrondie à la dizaine de milliers»: 87 654 321 -> 87 650 000 × 5 % = 4 382 500 > 3 % × 87 654 321 = 2 629 629)
#guard selectedOrdinary26? [] (isFacts) == some (87650000, 4382500, true)
-- provenance: statute (art. 01.02.04 «abattement de 50p.100 … sans excéder Ar 10 000 000»: 87 654 321 − 10 000 000 -> 77 650 000 × 5 % = 3 882 500)
#guard selectedOrdinary26? [] (isFacts [("certifiedAllowance", toJson (10000000 : Int)), ("allowanceVerified", Json.bool true)]) == some (77650000, 3882500, true)
-- provenance: statute (art. 01.02.04: an allowance of Ar 10 000 001 exceeds the cap; the stated facts are rejected)
#guard selectedOrdinary26? [] (isFacts [("certifiedAllowance", toJson (10000001 : Int)), ("allowanceVerified", Json.bool true)]) == none
-- provenance: statute (art. 01.02.05 2nd paragraph «3p.100 pour les nouveaux adhérents»: 87 650 000 × 3 % = 2 629 500; the 3 % of the unrounded base 2 629 629 is higher)
#guard selectedOrdinary26? [] (isFacts [("firstExercise3Verified", Json.bool true)]) == some (87650000, 2629629, true)
-- provenance: statute (art. 01.02.05 bis «réduction d'impôt de 2p.100 des charges»: 4 382 500 − 2 % × 12 345 678 (246 913) = 4 135 587)
#guard selectedOrdinary26? [] (isFacts [("certifiedCosts", toJson (12345678 : Int)), ("costsVerified", Json.bool true)]) == some (87650000, 4135587, true)
-- provenance: statute (arts. 01.02.02 I, 01.02.05: Ar 399 999 999 -> 399 990 000 × 5 % = 19 999 500)
#guard (defaultOrdinary "x" 399999999 "e" "s").map (·.due) == [19999500]
-- provenance: statute (LFI 2026 art. 01.02.02 I «inférieur à Ar 400 000 000»: at Ar 400 000 000 the IS synthétique no longer applies)
#guard selectedOrdinary26? [] (isFacts [("turnover", toJson (400000000 : Int))]) == none
-- provenance: statute (same: Ar 399 999 999 is still in the IS scope)
#guard selectedOrdinary26? [] (isFacts [("turnover", toJson (399999999 : Int))]) == some (87650000, 4382500, true)
-- provenance: statute (art. 01.02.05: 123 456 789 -> 123 450 000 × 5 % = 6 172 500)
#guard (defaultOrdinary "x" 123456789 "e" "s").map (·.due) == [6172500]
-- provenance: statute (art. 01.01.14 I A: at Ar 400 000 000 the IR applies, 20 % = 80 000 000)
#guard (defaultOrdinary "x" 400000000 "e" "s").map (·.due) == [80000000]
-- provenance: statute (CDI-LFI2025 art. 01.01.14 I A: 123 456 789 -> 123 456 000 × 20 % = 24 691 200 > 1 000 000 + 1 % × 400 000 000)
#guard (ordinaryCharge25 [] (irFacts 400000000) 123456789 false "e").map (·.due) == [24691200]
-- provenance: statute (CDI-LFI2025 art. 01.01.14 I A minimum «Ar 1 000 000 + 1 %»: taxable 0 -> 1 000 000 + 9 876 543 = 10 876 543)
#guard (ordinaryCharge25 [] (irFacts 987654321 [("taxableIncome", toJson (0 : Int))]) 1 false "e").map (·.due) == [10876543]
-- provenance: statute (CDI-LFI2025 art. 01.01.02: below Ar 400 000 000 without réel, no IR line)
#guard (ordinaryCharge25 [] (irFacts 399999999) 123456789 false "e").map (·.due) == []

end MgGlobal.Y2026
