import BrGlobal.MF
import BrGlobal.Shared.LegalFacts
import BrGlobal.Shared.StatutoryOps

/-!
# Brazil: Simples Nacional turnover-history & ownership-affiliation reader (`BrGlobal.SharedWiring`)

Implements Lei Complementar nº 123/2006 arts. 3 (II, §§ 2º, 4º I, III, IV, V, VII), 13, 16, 17, 18 (caput, §§ 1º-3º)
and Anexo I (Comércio, redação LC 155/2016; LC 214/2025 art. 3 § 1º & § 4º V in force 2025-01-01), verified against
Receita Federal Perguntas e Respostas Simples Nacional § 5.3.1 (p. 52 worked example: RBT12 = 220,000, RPA = 25,000 ->
effective rate 4.60 %, monthly DAS = 1,150).

Reads `company.businessPeriods[]`, `company.businessStartedOn`, `company.businessInterests[]`,
`company.businessActivity` ("commerce"), and optional `company.priorYearMonthlyReceipts` (12 monthly domestic net
receipts of `year - 1` when `year - 1` periods are not listed in `businessPeriods[]`).
-/

namespace BrGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

structure Annex1Bracket where
  upper : Int
  nominalBp : Int
  deduction : Int
  irpjBp : Int
  csllBp : Int
  cofinsBp : Int
  pisBp : Int
  cppBp : Int
  icmsBp : Int
  deriving Repr, Inhabited

def annex1Table : List Annex1Bracket := [
  { upper := 180000,  nominalBp := 400,  deduction := 0,      irpjBp := 550,  csllBp := 350,  cofinsBp := 1274, pisBp := 276, cppBp := 4150, icmsBp := 3400 },
  { upper := 360000,  nominalBp := 730,  deduction := 5940,   irpjBp := 550,  csllBp := 350,  cofinsBp := 1274, pisBp := 276, cppBp := 4150, icmsBp := 3400 },
  { upper := 720000,  nominalBp := 950,  deduction := 13860,  irpjBp := 550,  csllBp := 350,  cofinsBp := 1274, pisBp := 276, cppBp := 4200, icmsBp := 3350 },
  { upper := 1800000, nominalBp := 1070, deduction := 22500,  irpjBp := 550,  csllBp := 350,  cofinsBp := 1274, pisBp := 276, cppBp := 4200, icmsBp := 3350 },
  { upper := 3600000, nominalBp := 1430, deduction := 87300,  irpjBp := 550,  csllBp := 350,  cofinsBp := 1274, pisBp := 276, cppBp := 4200, icmsBp := 3350 },
  { upper := 4800000, nominalBp := 1900, deduction := 378000, irpjBp := 1350, csllBp := 1000, cofinsBp := 2827, pisBp := 613, cppBp := 4210, icmsBp := 0 }
]

def selectBracket (rbt12 : Int) : Annex1Bracket :=
  match annex1Table.find? (fun b => rbt12 ≤ b.upper) with
  | some b => b
  | none => annex1Table.getLast!

structure MonthlyComponents where
  total : Int := 0
  irpj : Int := 0
  csll : Int := 0
  cpp : Int := 0
  indirect : Int := 0
  deriving Repr

/-- Exact LC 123/2006 art. 18 § 1º-A formula: effectiveRate = (RBT12 * nominal - deduction) / RBT12; when RBT12 <= 0,
Bracket 1 nominal rate (4.00 %) applies. Rounded to nearest whole BRL per component. -/
def annex1Month (rbt12 rpa : Int) : MonthlyComponents :=
  let rpa := pos rpa
  if rpa == 0 then {} else
  let b := selectBracket (pos rbt12)
  -- numerator of monthly DAS before dividing by (if rbt12 > 0 then rbt12 * 10000 else 10000)
  let (dasNum, dasDen) :=
    if rbt12 ≤ 0 then (rpa * b.nominalBp, (10000 : Int))
    else (rpa * pos (rbt12 * b.nominalBp - b.deduction * 10000), rbt12 * 10000)
  let roundDiv (n d : Int) : Int := if d ≤ 0 then 0 else (pos n + d / 2) / d
  let tot := roundDiv dasNum dasDen
  let irpj := roundDiv (dasNum * b.irpjBp) (dasDen * 10000)
  let csll := roundDiv (dasNum * b.csllBp) (dasDen * 10000)
  let cpp  := roundDiv (dasNum * b.cppBp) (dasDen * 10000)
  let ind  := pos (tot - irpj - csll - cpp)
  { total := tot, irpj := irpj, csll := csll, cpp := cpp, indirect := ind }

def annex1MonthlyTotal (rbt12 rpa : Int) : Int := (annex1Month rbt12 rpa).total

-- Verified against Receita Federal Perguntas e Respostas Simples Nacional § 5.3.1 (p. 52):
-- RBT12 = 220,000, current month RPA = 25,000 => effective rate 4.60 %, monthly DAS = 1,150
#guard annex1MonthlyTotal 220000 25000 == 1150

def periodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("grossReceipts", .integer (some 0) none),
    ("exportReceipts", .integer (some 0) none),
    ("cancelledSales", .integer (some 0) none),
    ("payroll", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "grossReceipts", "exportReceipts", "cancelledSales", "payroll"]
  [("cancelledSales", "grossReceipts"), ("exportReceipts", "grossReceipts")]
  [("periodStart", "periodEnd")] [] true

def interestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("holderKind", .string ["individual", "legalEntity"]),
    ("targetRelation", .string ["thisCompanyOwner", "otherSimplesCompany", "otherRegularCompany", "profitEntityAdmin", "subsidiaryHeld"]),
    ("ownershipBp", .integer (some 0) (some 10000)),
    ("manager", .boolean),
    ("otherCompanyGrossReceipts", .integer (some 0) none)
  ]
  ["interestId", "holderKind", "targetRelation", "ownershipBp", "manager", "otherCompanyGrossReceipts"]
  [] [] [] false

def parseYearMonth (s : String) : Option (Nat × Nat) :=
  match s.splitOn "-" with
  | [ys, ms, _] =>
    match ys.toNat?, ms.toNat? with
    | some y, some m => some (y, m)
    | _, _ => none
  | _ => none

inductive BrSimplesOutcome where
  | inactive
  | unknownOrInvalid (msg : String)
  | disqualified (reason : String)
  | eligible (irpj csll cpp indirect annualRpa : Int)

def evaluateBr (g : CanonGlobal) : BrSimplesOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasPeriods := hasField co "businessPeriods" && co.getObjValD "businessPeriods" != .arr #[]
  let hasStart   := hasField co "businessStartedOn"
  let hasInt     := hasField co "businessInterests"
  let hasAct     := hasField co "businessActivity"
  let hasPrior   := hasField co "priorYearMonthlyReceipts"
  if !hasPeriods && !hasStart && !hasInt then .inactive
  else if !hasPeriods || !hasStart || !hasAct || !hasInt then
    .unknownOrInvalid "Simples Nacional evaluation requires businessPeriods, businessStartedOn, businessInterests and businessActivity together"
  else
  let vp := validateRecord (.array periodShape 1 36 (some "periodStart")) (co.getObjValD "businessPeriods") (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD "businessStartedOn") (Int.ofNat g.year) "company.businessStartedOn"
  let vi := validateRecord (.array interestShape 0 100 (some "interestId")) (co.getObjValD "businessInterests") (Int.ofNat g.year) "company.businessInterests"
  let va := validateRecord (.string ["commerce"]) (co.getObjValD "businessActivity") (Int.ofNat g.year) "company.businessActivity"
  let allIssues := vp.issues ++ vs.issues ++ vi.issues ++ va.issues
  if !allIssues.isEmpty then
    .unknownOrInvalid (String.intercalate "; " (allIssues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let started := strField co "businessStartedOn"
  let (startY, startM) := (parseYearMonth started).getD (g.year, 1)
  if startY > g.year then .unknownOrInvalid "businessStartedOn is after the assessment tax year" else
  let periods := (arrField co "businessPeriods").toList
  let netDom (p : Json) : Int := pos (intField p "grossReceipts" - intField p "cancelledSales" - intField p "exportReceipts")
  -- Build 12 prior-year monthly receipts + current-year monthly receipts
  let priorFromPeriods : List (Nat × Int) :=
    periods.filterMap fun p =>
      match parseYearMonth (strField p "periodStart") with
      | some (y, m) => if y + 1 == g.year then some (m, netDom p) else none
      | none => none
  let priorArrJson := (arrField co "priorYearMonthlyReceipts").toList
  let prior12Opt : Option (List Int) :=
    if !priorFromPeriods.isEmpty then
      some ((List.range 12).map fun idx =>
        let m := idx + 1
        match priorFromPeriods.find? (·.1 == m) with | some (_, v) => v | none => 0)
    else if priorArrJson.length == 12 && priorArrJson.all (fun x => (SharedFacts.getInteger x).isSome && (SharedFacts.getInteger x).getD 0 ≥ 0) then
      some (priorArrJson.map fun x => pos ((SharedFacts.getInteger x).getD 0))
    else if startY == g.year then
      some (List.replicate 12 0)
    else none
  match prior12Opt with
  | none => .unknownOrInvalid "prior 12-month receipt history required (provide prior-year months in businessPeriods or 12-element priorYearMonthlyReceipts)"
  | some prior12 =>
    let curPeriods : List (Nat × Int) :=
      periods.filterMap fun p =>
        match parseYearMonth (strField p "periodStart") with
        | some (y, m) => if y == g.year then some (m, netDom p) else none
        | none => none
    if curPeriods.isEmpty then .unknownOrInvalid "no current-year periods in businessPeriods" else
    let cur12 : List Int := (List.range 12).map fun idx =>
      let m := idx + 1
      match curPeriods.find? (·.1 == m) with | some (_, v) => v | none => 0
    let priorTotal := prior12.foldl (· + ·) 0
    let curTotal   := cur12.foldl (· + ·) 0
    if curTotal > pos g.company.turnover then
      .unknownOrInvalid "current-year domestic receipts in businessPeriods exceed company.turnover"
    else
    -- Ownership & art. 3 § 4º disqualifications
    let interests := (arrField co "businessInterests").toList
    let hasCorpOwner := interests.any fun i =>
      strField i "holderKind" == "legalEntity" && strField i "targetRelation" == "thisCompanyOwner" && intField i "ownershipBp" > 0
    let hasSubsidiary := interests.any fun i =>
      strField i "targetRelation" == "subsidiaryHeld" && intField i "ownershipBp" > 0
    let affiliatedReceipts := interests.foldl (fun acc i =>
      let rel := strField i "targetRelation"
      let bp  := intField i "ownershipBp"
      let mgr := boolField i "manager"
      let r   := pos (intField i "otherCompanyGrossReceipts")
      if rel == "otherSimplesCompany" && bp > 0 then acc + r
      else if rel == "otherRegularCompany" && bp > 1000 then acc + r
      else if rel == "profitEntityAdmin" && mgr then acc + r
      else acc) 0
    let priorCeiling : Int :=
      if startY + 1 == g.year then 400000 * Int.ofNat (13 - min 12 (max 1 startM))
      else 4800000
    let curCeiling : Int :=
      if startY == g.year then 400000 * Int.ofNat (13 - min 12 (max 1 startM))
      else 4800000
    if hasCorpOwner then .disqualified "LC 123/2006 art. 3 § 4º I: participation of another legal entity in capital"
    else if hasSubsidiary then .disqualified "LC 123/2006 art. 3 § 4º VII: participation in another legal entity"
    else if startY < g.year && priorTotal > priorCeiling then .disqualified "LC 123/2006 art. 3 II / § 2º: prior-year gross receipts above ceiling"
    else if curTotal > curCeiling then .disqualified "LC 123/2006 art. 3 II / § 2º: current-year gross receipts above ceiling"
    else if (max priorTotal curTotal) + affiliatedReceipts > 4800000 then
      .disqualified "LC 123/2006 art. 3 § 4º III-V: global gross receipts with affiliated companies above R$ 4,800,000"
    else if curTotal > 3600000 || priorTotal > 3600000 then
      -- Above the R$ 3,600,000 art. 19/20 state ICMS sublimit, ICMS is paid outside PGDAS-D under state rules
      .unknownOrInvalid "receipts above R$ 3,600,000 require separate state ICMS sublimit assessment (LC 123/2006 arts. 19-20)"
    else
      let history24 := prior12 ++ cur12
      let comps := (List.range 12).map fun idx =>
        let rpa := cur12.getD idx 0
        let rbt12 := (history24.drop idx |>.take 12).foldl (· + ·) 0
        annex1Month rbt12 rpa
      let totIrpj := comps.foldl (fun n c => n + c.irpj) 0
      let totCsll := comps.foldl (fun n c => n + c.csll) 0
      let totCpp  := comps.foldl (fun n c => n + c.cpp) 0
      let totInd  := comps.foldl (fun n c => n + c.indirect) 0
      .eligible totIrpj totCsll totCpp totInd curTotal

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if f.name != "1200 IRPJ" then f else
      { f with run := fun args g prev =>
          match evaluateBr g with
          | .eligible irpj csll _ _ annualRpa =>
            let whtCharges := BrGlobal.Corporate.wht.charges g.company
            let st := "LC 123/2006 arts. 3, 13, 18 e Anexo I (Simples Nacional — Comércio: alíquota efetiva mensal sobre RBT12)"
            [flatCharge .cit "Simples Nacional — IRPJ (LC 123/2006 Anexo I)" irpj (base := annualRpa) (statute := st),
             flatCharge .cit "Simples Nacional — CSLL (LC 123/2006 Anexo I)" csll (base := annualRpa) (statute := st)]
            ++ whtCharges
          | _ => f.run args g prev }) ++ [
      { name := "Simples Nacional — CPP e tributos indiretos integrados (LC 123/2006 Anexo I)",
        covers := [],
        run := fun _ g _ =>
          match evaluateBr g with
          | .eligible _ _ cpp ind annualRpa =>
            let st := "LC 123/2006 arts. 13, 18 e Anexo I (partilha integrada: CPP patronal, Cofins, PIS/Pasep e ICMS)"
            (if cpp > 0 then [flatCharge .sscEmployer "Simples Nacional — CPP patronal (Anexo I)" cpp (bearer := .entity) (level := .social) (base := annualRpa) (statute := st)] else [])
            ++ (if ind > 0 then [flatCharge .vat "Simples Nacional — Cofins, PIS/Pasep e ICMS (Anexo I)" ind (bearer := .entity) (base := annualRpa) (statute := st)] else [])
          | _ => [] }
    ],
    unsupported := fun args g =>
      let base := m.unsupported args g
      match evaluateBr g with
      | .unknownOrInvalid msg => base ++ ["1200 Simples Nacional facts not modelled (incomplete): " ++ msg]
      | _ => base }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end BrGlobal.SharedWiring
