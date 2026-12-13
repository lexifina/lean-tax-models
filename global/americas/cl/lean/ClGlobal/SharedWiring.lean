import ClGlobal.MF
import ClGlobal.Shared.LegalFacts
import ClGlobal.Shared.StatutoryOps
import ClGlobal.Y2026.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead
import ClGlobal.FamilyIds

/-!
# Chile: Régimen Pro Pyme turnover-history, passive-income & related-entity reader (`ClGlobal.SharedWiring`)

Implements Ley sobre Impuesto a la Renta (DL 824, `cl/law/lir_2025-07-01.txt`) art. 14 letra D) N° 1 letras (a), (b),
(c) y N° 3, together with Ley 21.755 art. 25 (12.5 % Impuesto de Primera Categoría for exercises 2025, 2026 and 2027):
* Initial effective capital `<= 85,000 UF` (`initialCapitalPesos`);
* Average annual gross giro receipts over the 3 preceding exercises (or actual preceding exercises since start)
  `<= 75,000 UF` (may exceed once if `priorExceedanceCount == 0`, but no exercise may exceed `85,000 UF`), aggregating
  related-entity receipts under Código Tributario art. 8 N° 17 (`businessInterests`);
* Passive receipts under art. 14 D N° 1 letra (c) `<= 35 %` of current-year gross giro receipts;
* Uses year-specific Dec 31 UF (`ClGlobal.ufToPesos` in 2025, `ClGlobal.Y2026.Capital.ufToPesos26` in 2026).
-/

namespace ClGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts ClGlobal

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def ufForYear (year : Nat) (uf : Int) : Int :=
  if year ≥ 2026 then ClGlobal.Y2026.Capital.ufToPesos26 uf else ClGlobal.ufToPesos uf

def periodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("grossGiroReceipts", .integer (some 0) none),
    ("passiveReceipts", .integer (some 0) none),
    ("cashDeductions", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "grossGiroReceipts", "passiveReceipts", "cashDeductions"]
  [] [("periodStart", "periodEnd")] [] false

def interestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("relationKind", .string ["controllerOrCommonControl", "proportionalRelated"]),
    ("participationBp", .integer (some 0) (some 10000)),
    ("entityAnnualReceipts", .integer (some 0) none)
  ]
  ["interestId", "relationKind", "participationBp", "entityAnnualReceipts"]
  [] [] [] false

def parseYear (s : String) : Option Nat :=
  match s.splitOn "-" with | ys :: _ => ys.toNat? | _ => none

inductive ClProPymeOutcome where
  | inactive
  | invalidOrUnknown (msg : String)
  | disqualified
  | eligible (cashBase : Int)

def evaluateCl (g : CanonGlobal) : ClProPymeOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasP := hasField co "businessPeriods" && co.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasS := hasField co "businessStartedOn"
  let hasI := hasField co "businessInterests"
  if !hasP && !hasS && !hasI then .inactive
  else if !hasP || !hasS || !hasI || !hasField co "initialCapitalPesos" then
    .invalidOrUnknown "Pro Pyme (LIR art. 14 D) requires businessPeriods, businessStartedOn, businessInterests and initialCapitalPesos together"
  else
  let vp := validateRecord (.array periodShape 1 48 (some "periodStart")) (co.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat g.year) "company.businessStartedOn"
  let vi := validateRecord (.array interestShape 0 100 (some "interestId")) (co.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat g.year) "company.businessInterests"
  let vc := validateRecord (.integer (some 0) none) (co.getObjValD TaxKernel.K.«initialCapitalPesos».name) (Int.ofNat g.year) "company.initialCapitalPesos"
  let issues := vp.issues ++ vs.issues ++ vi.issues ++ vc.issues
  if !issues.isEmpty then
    .invalidOrUnknown (String.intercalate "; " (issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let startY := (parseYear (TaxKernel.K.«businessStartedOn».str co)).getD g.year
  if startY > g.year then .invalidOrUnknown "businessStartedOn is after the assessment year" else
  let uf75k := ufForYear g.year 75000
  let uf85k := ufForYear g.year 85000
  if pos (TaxKernel.K.«initialCapitalPesos».int co) > uf85k then .disqualified else
  let periods := (TaxKernel.K.«businessPeriods».arr co).toList
  let interests := (TaxKernel.K.«businessInterests».arr co).toList
  let relatedAdd := interests.foldl (fun acc i =>
    let r := pos (TaxKernel.K.«entityAnnualReceipts».int i)
    if TaxKernel.K.«relationKind».str i == "controllerOrCommonControl" then acc + r
    else acc + divR .down (r * pos (TaxKernel.K.«participationBp».int i)) 10000) 0
  let sumForYear (y : Nat) : Int × Int × Int × Bool :=
    periods.foldl (fun (gr, pa, cd, seen) p =>
      if (parseYear (TaxKernel.K.«periodStart».str p)).getD 0 == y then
        (gr + pos (TaxKernel.K.«grossGiroReceipts».int p), pa + pos (TaxKernel.K.«passiveReceipts».int p), cd + pos (TaxKernel.K.«cashDeductions».int p), true)
      else (gr, pa, cd, seen)) (0, 0, 0, false)
  let (curGiro, curPassive, curDed, hasCur) := sumForYear g.year
  if !hasCur then .invalidOrUnknown "businessPeriods must include the current assessment year" else
  if curGiro + curPassive > pos g.company.turnover then
    .invalidOrUnknown "current-year receipts in businessPeriods exceed company.turnover"
  else
  -- Prior 3 exercises (y-3, y-2, y-1) where y >= startY
  let priorYears := [g.year - 3, g.year - 2, g.year - 1].filter (fun y => y ≥ startY && y < g.year)
  let priorTotals := priorYears.filterMap fun y =>
    let (gr, pa, _, seen) := sumForYear y
    if seen then some (gr + pa + relatedAdd) else none
  if startY < g.year && priorTotals.isEmpty then
    .invalidOrUnknown "prior-exercise receipts required in businessPeriods for enterprises started before the tax year"
  else
  let anyOver85k := (curGiro + curPassive + relatedAdd > uf85k) || priorTotals.any (· > uf85k)
  let avgOver75k :=
    if priorTotals.isEmpty then false
    else priorTotals.foldl (· + ·) 0 > uf75k * Int.ofNat priorTotals.length
  let passiveOver35 := 100 * curPassive > 35 * pos curGiro
  if anyOver85k || avgOver75k || passiveOver35 then
    .disqualified
  else
    .eligible (pos (curGiro + curPassive - curDed))

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if f.id != some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional then f else
      { f with run := fun args g prev =>
          match evaluateCl g with
          | .eligible cashBase =>
            let co0 := g.company
            let taxDue := divR .down (1250 * cashBase) 10000
            let st := "LIR art. 14 letra D) N° 1 y N° 3, art. 20 inc. 1; Ley 21.755 art. 25 (Pro Pyme 12,5 % sobre base percibida/egresos efectivos, ejercicios 2025-2027)"
            [charge .cit "Impuesto de primera categoría (Pro Pyme art. 14 D)" cashBase id (fun _ => taxDue) (statute := st)]
            ++ ((co0.paymentsAbroad.zipIdx.filter fun (p, _) => p.kind == .dividend).map fun (p, i) =>
                  charge (if p.toCompany then .cit else .pit) "Impuesto adicional (dividendos)" p.amount id
                    (fun x => Corporate.adicionalDividend 1250 x) (event := s!"payment {i + 1} (dividend)") (bearer := .withheld)
                    (statute := "LIR art. 58 N° 2, art. 63 (credit at 12,5 % Pro Pyme rate)"))
            ++ Corporate.whtOther.charges { co0 with paymentsAbroad := co0.paymentsAbroad.filter (·.kind != .dividend) }
          | _ => f.run args g prev }),
    unsupported := fun args g =>
      let base := m.unsupported args g
      match evaluateCl g with
      | .invalidOrUnknown msg => base ++ ["1200 Pro Pyme (LIR art. 14 D) facts not modelled (grade C): " ++ msg]
      | _ => base }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end ClGlobal.SharedWiring
