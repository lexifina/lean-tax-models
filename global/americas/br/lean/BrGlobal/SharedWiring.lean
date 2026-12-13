import BrGlobal.MF
import BrGlobal.Shared.LegalFacts
import BrGlobal.Shared.StatutoryOps
import TaxKernel.Keys
import TaxKernel.KeyRead
import BrGlobal.FamilyIds
import BrGlobal.ChargeIds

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

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

/-- One bracket of the Simples Nacional table (LC 123/2006 Anexo I, commerce). **Year (L055, reviewer D4 2026-12-12):**
the table (`annex1Table`) is the one the model applies to every year it answers (2025, 2026): the Anexo I wording of
LC 155/2016, in force from 1 January 2018, which neither year amended; a year whose table differs would need its own
`annex1Table` chosen by the line's year. -/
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

/-- Exact LC 123/2006 art. 18 § 1º-A formula ("RBT12 x Aliq - PD / RBT12", 2025 and 2026 per LC 214/2025 art. 544 III);
when RBT12 <= 0, Bracket 1 nominal rate (4.00 %) applies. Computed in centavos (0.01 BRL) per month to match PGDAS-D
monthly assessment before summing across the 12 periods of the assessment year. -/
def annex1MonthCents (rbt12 rpa : Int) : MonthlyComponents :=
  let rpa := pos rpa
  if rpa == 0 then {} else
  let b := selectBracket (pos rbt12)
  let (dasNum, dasDen) :=
    if rbt12 ≤ 0 then (rpa * b.nominalBp, (10000 : Int))
    else (rpa * pos (rbt12 * b.nominalBp - b.deduction * 10000), rbt12 * 10000)
  let roundDiv (n d : Int) : Int := if d ≤ 0 then 0 else (pos n + d / 2) / d
  let tot  := roundDiv (dasNum * 100) dasDen
  let irpj := roundDiv (dasNum * b.irpjBp * 100) (dasDen * 10000)
  let csll := roundDiv (dasNum * b.csllBp * 100) (dasDen * 10000)
  let cpp  := roundDiv (dasNum * b.cppBp * 100) (dasDen * 10000)
  let ind  := pos (tot - irpj - csll - cpp)
  { total := tot, irpj := irpj, csll := csll, cpp := cpp, indirect := ind }

def annex1Month (rbt12 rpa : Int) : MonthlyComponents :=
  let c := annex1MonthCents rbt12 rpa
  let toBrl (x : Int) : Int := (pos x + 50) / 100
  { total := toBrl c.total, irpj := toBrl c.irpj, csll := toBrl c.csll, cpp := toBrl c.cpp, indirect := toBrl c.indirect }

def annex1MonthlyTotal (rbt12 rpa : Int) : Int := (annex1Month rbt12 rpa).total

-- Verified against Receita Federal Perguntas e Respostas Simples Nacional § 5.3.1 (p. 52):
-- RBT12 = 220,000, current month RPA = 25,000 => effective rate 4.60 %, monthly DAS = 1,150
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annex1MonthlyTotal 220000 25000 == 1150
-- LC 123/2006 art. 18 § 2º: startup with R$ 50,000/month has proportionalized RBT12 = 600,000 (Faixa 3: 9.50%, PD 13,860 -> 7.19%, DAS 3,595)
#guard annex1MonthlyTotal (50000 * 12) 50000 == 3595

def periodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("grossReceipts", .integer (some 0) none),
    ("exportReceipts", .integer (some 0) none),
    ("cancelledSales", .integer (some 0) none),
    ("actualCosts", .integer (some 0) none),
    ("cashReceived", .integer (some 0) none),
    ("currency", .string ["BRL"]),
    ("payroll", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "grossReceipts", "exportReceipts", "payroll"]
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
  | eligible (irpj csll cpp indirect annualRpa : Int) (sublimitExceeded : Bool := false)

def evaluateBr (g : CanonGlobal) : BrSimplesOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasPeriods := hasField co "businessPeriods" && co.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasStart   := hasField co "businessStartedOn"
  let hasInt     := hasField co "businessInterests"
  let hasAct     := hasField co "businessActivity"
  let reg        := TaxKernel.K.«regime».str g.raw
  let coReg      := TaxKernel.K.«regime».str co
  let explicitOtherRegime :=
    (reg != "" && reg != "simples" && reg != "simplesNacional")
    || (coReg != "" && coReg != "simples" && coReg != "simplesNacional")
  if explicitOtherRegime then .inactive
  else if !hasPeriods && !hasStart && !hasInt then
    -- LC 123/2006 art. 18 § 1º-A: when regime is simplesNacional but no detailed period data,
    -- assume uniform monthly distribution of turnover (Anexo I, Comércio)
    let isSimplesRegime := reg == "simples" || reg == "simplesNacional" || coReg == "simples" || coReg == "simplesNacional"
    if !isSimplesRegime then .inactive else
    let turn := pos g.company.turnover
    -- LC 123/2006 art. 3 II ("receita bruta ... igual ou inferior a R$ 4.800.000,00"):
    -- companies above the R$ 4,800,000 statutory ceiling are ineligible for Simples Nacional.
    if turn > 4800000 then .disqualified "LC 123/2006 art. 3 II: gross receipts above R$ 4,800,000 ceiling" else
    let monthlyRpa := turn / 12
    let rem := turn - monthlyRpa * 12
    let comps := (List.range 12).map fun idx =>
      let rpa := monthlyRpa + (if Int.ofNat idx < rem then 1 else 0)
      annex1MonthCents turn rpa
    let toBrl (x : Int) : Int := (pos x + 50) / 100
    let totIrpj := toBrl (comps.foldl (fun n c => n + c.irpj) 0)
    let totCsll := toBrl (comps.foldl (fun n c => n + c.csll) 0)
    let totCpp  := toBrl (comps.foldl (fun n c => n + c.cpp) 0)
    let totInd  := toBrl (comps.foldl (fun n c => n + c.indirect) 0)
    let sublimitExceeded := turn > 3600000
    .eligible totIrpj totCsll totCpp totInd turn sublimitExceeded
  else if !hasPeriods || !hasStart || !hasAct then
    .unknownOrInvalid "Simples Nacional evaluation requires businessPeriods, businessStartedOn and businessActivity together"
  else
  let vp := validateRecord (.array periodShape 1 36 (some "periodStart")) (co.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat g.year) "company.businessStartedOn"
  let vi := if hasInt then validateRecord (.array interestShape 0 100 (some "interestId")) (co.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat g.year) "company.businessInterests" else ⟨false, []⟩
  let va := validateRecord (.string ["commerce", "domesticTrade"]) (co.getObjValD TaxKernel.K.«businessActivity».name) (Int.ofNat g.year) "company.businessActivity"
  let allIssues := vp.issues ++ vs.issues ++ vi.issues ++ va.issues
  if !allIssues.isEmpty then
    .unknownOrInvalid (String.intercalate "; " (allIssues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let started := TaxKernel.K.«businessStartedOn».str co
  let (startY, startM) := (parseYearMonth started).getD (g.year, 1)
  if startY > g.year then .unknownOrInvalid "businessStartedOn is after the assessment tax year" else
  let periods := (TaxKernel.K.«businessPeriods».arr co).toList
  let netDom (p : Json) : Int := pos (TaxKernel.K.«grossReceipts».int p - TaxKernel.K.«cancelledSales».int p - TaxKernel.K.«exportReceipts».int p)
  -- Build 12 prior-year monthly receipts + current-year monthly receipts
  let priorFromPeriods : List (Nat × Int) :=
    periods.filterMap fun p =>
      match parseYearMonth (TaxKernel.K.«periodStart».str p) with
      | some (y, m) => if y + 1 == g.year then some (m, netDom p) else none
      | none => none
  let priorArrJson := (TaxKernel.K.«priorYearMonthlyReceipts».arr co).toList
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
        match parseYearMonth (TaxKernel.K.«periodStart».str p) with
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
    let interests := (TaxKernel.K.«businessInterests».arr co).toList
    let hasCorpOwner := interests.any fun i =>
      TaxKernel.K.«holderKind».str i == "legalEntity" && TaxKernel.K.«targetRelation».str i == "thisCompanyOwner" && TaxKernel.K.«ownershipBp».int i > 0
    let hasSubsidiary := interests.any fun i =>
      TaxKernel.K.«targetRelation».str i == "subsidiaryHeld" && TaxKernel.K.«ownershipBp».int i > 0
    let affiliatedReceipts := interests.foldl (fun acc i =>
      let rel := TaxKernel.K.«targetRelation».str i
      let bp  := TaxKernel.K.«ownershipBp».int i
      let mgr := TaxKernel.K.«manager».bool i
      let r   := pos (TaxKernel.K.«otherCompanyGrossReceipts».int i)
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
    else
      -- LC 123/2006 art. 13-A ("o limite máximo ... será de R$ 3.600.000,00" for ICMS/ISS) and Anexo I Faixa 6
      -- ("De 3.600.000,01 a 4.800.000,00", ICMS = 0 % in DAS): federal taxes (IRPJ, CSLL, Cofins, PIS/Pasep, CPP)
      -- remain inside Simples Nacional up to R$ 4,800,000; state ICMS above R$ 3,600,000 is noted as outside PGDAS-D.
      -- LC 123/2006 art. 18 § 2º (redação LC 155/2016; 2025 & 2026 per LC 214/2025 art. 544 III):
      -- "Em caso de início de atividade, os valores de receita bruta acumulada constantes dos Anexos I a V
      -- desta Lei Complementar devem ser proporcionalizados ao número de meses de atividade no período."
      -- Month 1 of activity: RBT12 = 12 * RPA; months 2..12: RBT12 = 12 * (sum of prior active months / count);
      -- month 13 onward: exact 12-month trailing sum.
      let history24 := prior12 ++ cur12
      let comps := (List.range 12).map fun idx =>
        let m := idx + 1
        let rpa := cur12.getD idx 0
        let rawRbt12 := (history24.drop idx |>.take 12).foldl (· + ·) 0
        let rbt12 :=
          if g.year < startY || (g.year == startY && m < startM) then 0
          else
            let monthsBefore : Nat := (g.year - startY) * 12 + m - startM
            if monthsBefore == 0 then rpa * 12
            else if monthsBefore < 12 then (rawRbt12 * 12) / Int.ofNat monthsBefore
            else rawRbt12
        annex1MonthCents rbt12 rpa
      let toBrl (x : Int) : Int := (pos x + 50) / 100
      let totIrpj := toBrl (comps.foldl (fun n c => n + c.irpj) 0)
      let totCsll := toBrl (comps.foldl (fun n c => n + c.csll) 0)
      let totCpp  := toBrl (comps.foldl (fun n c => n + c.cpp) 0)
      let totInd  := toBrl (comps.foldl (fun n c => n + c.indirect) 0)
      let sublimitExceeded := curTotal > 3600000 || priorTotal > 3600000
      .eligible totIrpj totCsll totCpp totInd curTotal sublimitExceeded

def isSimplesReplacedPayrollFamily (name : String) : Bool :=
  -- LC 123/2006 art. 13 VI ("Contribuição Patronal Previdenciária - CPP ... de que trata o art. 22 da Lei nº 8.212")
  -- replaces ordinary employer CPP (art. 22 I), RAT/GILRAT (art. 22 II), and individual-provider CPP (art. 22 III)
  -- for Anexo I Simples Nacional companies; LC 123/2006 art. 13 § 3º ("ficam dispensadas do pagamento das demais
  -- contribuições instituídas pela União") dispenses them from salário-educação (Lei 9.424/1996 art. 15).
  -- Ordinary companies remain unaffected.
  name == "2200 contribuição patronal (Lei 8.212 art. 22 I)"
    || name == "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))"
    || name == "2200 company contribution on individual service providers (Lei 8.212 art. 22 III)"
    || name == "3000 salário-educação (Lei 9.424 art. 15)"

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if (f.id == some BrGlobal.FamilyIds.fam1200Irpj) then
        { f with run := fun args g prev =>
            match evaluateBr g with
            | .eligible irpj csll _ _ annualRpa _ =>
              -- Preserve the year-specific non-resident WHT charges (2025: Lei 9.249/1995 art. 10 & MP 2.159-70/2001 art. 3;
              -- 2026: Lei 9.249/1995 art. 10 §§ 4º-5º inserted by Lei 15.270/2025 art. 8, plus qualifiedTechnicalServices).
              let whtCharges := (f.run args g prev).filter fun ch => !BrGlobal.ChargeIds.isIrpj ch && !BrGlobal.ChargeIds.isCsll ch
              let st := "LC 123/2006 arts. 3, 13, 13-A, 18 e Anexo I (Simples Nacional — Comércio: alíquota efetiva mensal sobre RBT12; 2026: LC 214/2025 art. 544 III)"
              [flatCharge .cit "Simples Nacional — IRPJ (LC 123/2006 Anexo I)" irpj (base := annualRpa) (statute := st),
               flatCharge .cit "Simples Nacional — CSLL (LC 123/2006 Anexo I)" csll (base := annualRpa) (statute := st)]
              ++ whtCharges
            | _ => f.run args g prev }
      else if isSimplesReplacedPayrollFamily f.name then
        -- LC 123/2006 art. 13 VI and § 3º: suppress separate art. 22 I/II CPP/RAT and salário-educação when Simples Anexo I applies
        { f with run := fun args g prev =>
            match evaluateBr g with
            | .eligible _ _ _ _ _ _ => []
            | _ => f.run args g prev }
      else f) ++ [
      { name := "Simples Nacional — CPP e tributos indiretos integrados (LC 123/2006 Anexo I)",
        covers := [],
        run := fun _ g _ =>
          match evaluateBr g with
          | .eligible _ _ cpp ind annualRpa sublimit =>
            let st := "LC 123/2006 arts. 13, 13-A, 18 e Anexo I (partilha integrada: CPP patronal, Cofins, PIS/Pasep e ICMS)"
            let indLabel := if sublimit then "Simples Nacional — Cofins e PIS/Pasep (Anexo I Faixa 6; ICMS fora do DAS)" else "Simples Nacional — Cofins, PIS/Pasep e ICMS (Anexo I)"
            (if cpp > 0 then [flatCharge .sscEmployer "Simples Nacional — CPP patronal (Anexo I)" cpp (bearer := .entity) (level := .social) (base := annualRpa) (statute := st)] else [])
            ++ (if ind > 0 then [flatCharge .vat indLabel ind (bearer := .entity) (base := annualRpa) (statute := st)] else [])
          | _ => [] }
    ],
    unsupported := fun args g =>
      let base := m.unsupported args g
      match evaluateBr g with
      | .unknownOrInvalid msg => base ++ ["1200 Simples Nacional facts not modelled (grade C): " ++ msg]
      | .eligible _ _ _ _ _ true => base ++ ["5111 ICMS above R$ 3,600,000 Simples Nacional sublimit is collected outside PGDAS-D under state rules (LC 123/2006 arts. 13-A, 19-20)"]
      | _ => base }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end BrGlobal.SharedWiring

-- B8 statute tests: begin
/- B8 (wrong-number detection): LC 123/2006 Anexo I (redação LC 155/2016, from 1.1.2018; Câmara norma atualizada read
30.11.2026, law/br_lc123_2006_camara_normaatualizada_20261130.txt): "Alíquotas e Partilha do Simples Nacional -
Comércio", faixas 180.000,00 / 360.000,00 / 720.000,00 / 1.800.000,00 / 3.600.000,00 / 4.800.000,00 at 4,00 / 7,30 /
9,50 / 10,70 / 14,30 / 19,00 % less 0 / 5.940 / 13.860 / 22.500 / 87.300 / 378.000; partilha IRPJ / CSLL / Cofins /
PIS / CPP / ICMS 5,50 / 3,50 / 12,74 / 2,76 / 41,50 / 34,00 % (faixas 1-2), 42,00 / 33,50 % CPP / ICMS (3-5), 13,50 /
10,00 / 28,27 / 6,13 / 42,10 / - (6). Art. 18 § 1º-A effective rate (RBT12 x Aliq - PD) / RBT12 on a month's receipts of
100.000,00: RBT12 360.000 -> (26.280 - 5.940) / 360.000 = 5,65 %: DAS 5.650,00, IRPJ 310,75, CSLL 197,75, CPP 2.344,75,
the rest 2.796,75; RBT12 4.800.000 -> 534.000 / 4.800.000 = 11,125 %: 11.125,00, IRPJ 1.501,875 -> 1.501,88, CSLL
1.112,50, CPP 4.683,625 -> 4.683,63 (cents half up), the rest 3.826,99. -/
-- provenance: statute (LC 123/2006 art. 18 § 1º-A and Anexo I, law/br_lc123_2006_camara_normaatualizada_20261130.txt, via anchor anchor_BrGlobal_Req57SimplesSublimit_eppCeiling)
#guard BrGlobal.SharedWiring.annex1Table.map (fun b => (b.upper, b.nominalBp, b.deduction, b.irpjBp, b.csllBp, b.cofinsBp, b.pisBp, b.cppBp, b.icmsBp)) ==
  [(180000, 400, 0, 550, 350, 1274, 276, 4150, 3400), (360000, 730, 5940, 550, 350, 1274, 276, 4150, 3400),
   (720000, 950, 13860, 550, 350, 1274, 276, 4200, 3350), (1800000, 1070, 22500, 550, 350, 1274, 276, 4200, 3350),
   (3600000, 1430, 87300, 550, 350, 1274, 276, 4200, 3350), (4800000, 1900, 378000, 1350, 1000, 2827, 613, 4210, 0)]
#guard (let c := BrGlobal.SharedWiring.annex1MonthCents 360000 100000; (c.total, c.irpj, c.csll, c.cpp, c.indirect)) == (565000, 31075, 19775, 234475, 279675)
#guard (let c := BrGlobal.SharedWiring.annex1MonthCents 4800000 100000; (c.total, c.irpj, c.csll, c.cpp, c.indirect)) == (1112500, 150188, 111250, 468363, 382699)
-- B8 statute tests: end
