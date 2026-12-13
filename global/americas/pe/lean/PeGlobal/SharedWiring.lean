import PeGlobal.Model
import PeGlobal.Y2026.Model
import PeGlobal.Shared.LegalFacts
import PeGlobal.Shared.StatutoryOps
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import PeGlobal.FamilyIds

/-!
# Peru: Régimen MYPE Tributario — RMT (`PeGlobal.SharedWiring`)

Implements Decreto Legislativo N° 1269 (`cover/blockers/work/W3/sources/pe_1269.txt.gz`) arts. 1, 3 (incs. a, b, c),
5, 8 y 9:
* Domiciled corporate taxpayers whose annual net income does not exceed `1,700 UIT` in the prior and current tax years
  (`UIT = S/ 5,350` in 2025 per D.S. 260-2024-EF; `UIT = S/ 5,500` in 2026 per `PeGlobal.Y2026`), aggregating net
  annual income of capital-linked persons/entities under art. 3 (a) (`businessInterests`) and excluding branches/PEs of
  foreign entities under art. 3 (b);
* Exceeding `1,700 UIT` in any month triggers full-year General Regime (29.5 %, art. 9.1);
* Eligible RMT rate under art. 5: **10 %** on the first `15 UIT` of net annual taxable profit and **29.50 %** above
  `15 UIT`.
-/

namespace PeGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def uitOf (year : Nat) : Int := if year ≥ 2026 then 5500 else 5350

def periodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("netReceipts", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "netReceipts"]
  [] [("periodStart", "periodEnd")] [] true

def interestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("relationKind", .string ["capitalLinkedEntity", "foreignBranchOrPe", "individualOwner"]),
    ("ownershipBp", .integer (some 0) (some 10000)),
    ("linkedEntityNetIncome", .integer (some 0) none)
  ]
  ["interestId", "relationKind", "ownershipBp", "linkedEntityNetIncome"]
  [] [] [] false

def parseYear (s : String) : Option Nat :=
  match s.splitOn "-" with | ys :: _ => ys.toNat? | _ => none

inductive PeRmtOutcome where
  | inactive
  | invalidOrUnknown (msg : String)
  | disqualified
  | eligible (taxableProfit rmtTax : Int)

def evaluatePe (g : CanonGlobal) : PeRmtOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasP := hasField co "businessPeriods" && co.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasS := hasField co "businessStartedOn"
  let hasI := hasField co "businessInterests"
  if !hasP && !hasS && !hasI then .inactive
  else if !hasP || !hasS || !hasI || !hasField co "priorYearTotalReceipts" then
    .invalidOrUnknown "RMT (D.Leg. 1269) requires businessPeriods, businessStartedOn, businessInterests and priorYearTotalReceipts together"
  else
  let vp := validateRecord (.array periodShape 1 12 (some "periodStart")) (co.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat g.year) "company.businessStartedOn"
  let vi := validateRecord (.array interestShape 0 100 (some "interestId")) (co.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat g.year) "company.businessInterests"
  let vpr := validateRecord (.integer (some 0) none) (co.getObjValD TaxKernel.K.«priorYearTotalReceipts».name) (Int.ofNat g.year) "company.priorYearTotalReceipts"
  let issues := vp.issues ++ vs.issues ++ vi.issues ++ vpr.issues
  if !issues.isEmpty then
    .invalidOrUnknown (String.intercalate "; " (issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let startY := (parseYear (TaxKernel.K.«businessStartedOn».str co)).getD g.year
  if startY > g.year then .invalidOrUnknown "businessStartedOn is after the assessment year" else
  let ps := (TaxKernel.K.«businessPeriods».arr co).toList
  if ps.any (fun p => (parseYear (TaxKernel.K.«periodStart».str p)).getD 0 != g.year) then
    .invalidOrUnknown "all businessPeriods must lie in the assessment year"
  else
  let curNetReceipts := ps.foldl (fun n p => n + pos (TaxKernel.K.«netReceipts».int p)) 0
  if curNetReceipts > pos g.company.turnover then
    .invalidOrUnknown "netReceipts in businessPeriods exceed company.turnover"
  else
  let interests := (TaxKernel.K.«businessInterests».arr co).toList
  let isForeignPe := interests.any (fun i => TaxKernel.K.«relationKind».str i == "foreignBranchOrPe")
  let linkedIncome := interests.foldl (fun n i =>
    if TaxKernel.K.«relationKind».str i == "capitalLinkedEntity" && TaxKernel.K.«ownershipBp».int i > 0 then
      n + pos (TaxKernel.K.«linkedEntityNetIncome».int i)
    else n) 0
  let uit := uitOf g.year
  let cap1700 := 1700 * uit
  let priorRec := pos (TaxKernel.K.«priorYearTotalReceipts».int co)
  -- Art. 1, art. 3 (a)-(c) & art. 9.1: whole-year General Regime on exceedance or disqualification
  if isForeignPe || (startY < g.year && priorRec > cap1700) || curNetReceipts > cap1700 || (curNetReceipts + linkedIncome > cap1700) then
    .disqualified
  else
    let t := PeGlobal.Corporate.regime.taxableProfit g.company
    let band15 := 15 * uit
    let b1 := min t band15
    let b2 := pos (t - band15)
    let rmtTax := divR .down (1000 * b1 + 2950 * b2) 10000
    .eligible t rmtTax

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if (f.id != some PeGlobal.FamilyIds.fam1200ImpuestoALaRentaTerceraCategoria) then f else
      { f with run := fun args g prev =>
          match evaluatePe g with
          | .eligible t rmtTax =>
            let st := s!"Decreto Legislativo N° 1269 arts. 1, 3, 5 y 9 (Régimen MYPE Tributario: 10 % hasta 15 UIT y 29,5 % sobre el exceso; tope 1.700 UIT, UIT S/ {uitOf g.year})"
            [charge .cit "Impuesto a la renta — Régimen MYPE Tributario (D.Leg. 1269)" (PeGlobal.Corporate.regime.beforeLosses g.company)
              (fun _ => t) (fun _ => rmtTax) (statute := st)]
            ++ PeGlobal.Corporate.wht.charges g.company
          | _ => f.run args g prev }),
    unsupported := fun args g =>
      let base := m.unsupported args g
      match evaluatePe g with
      | .invalidOrUnknown msg => base ++ ["1200 Régimen MYPE Tributario (D.Leg. 1269) facts not modelled (grade C): " ++ msg]
      | .eligible _ _ => base.filter (fun s => s != "RMT and RER regimes for small companies not modelled")
      | _ => base }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end PeGlobal.SharedWiring

-- B7 statute tests: begin (soles, ejercicio 2026; expected values by arithmetic from the anchored UIT (PeGlobal/Anchors.lean) and the quoted D. Leg. 1269 articles; not the model's output)
section B7Rmt
open Lean
private def b7co (profit net prior : Int) (interests : Array Json := #[]) : TaxKernel.Global.CanonGlobal :=
  match TaxKernel.Global.parseGlobal (Json.mkObj [("id", "p"), ("year", (2026 : Nat)), ("entity", "company"),
    ("company", Json.mkObj [("turnover", toJson net), ("profit", toJson profit),
      ("businessPeriods", Json.arr #[Json.mkObj [("periodStart", "2026-01-01"), ("periodEnd", "2026-12-31"), ("netReceipts", toJson net)]]),
      ("businessStartedOn", "2020-01-01"), ("businessInterests", Json.arr interests), ("priorYearTotalReceipts", toJson prior)])]) with
  | .ok g => g
  | .error _ => default
/-- the RMT tax, or -1 when the company is outside the RMT (Régimen General), -2 / -3 otherwise -/
private def b7rmt (o : PeGlobal.SharedWiring.PeRmtOutcome) : Int :=
  match o with
  | .eligible _ t => t
  | .disqualified => -1
  | .inactive => -2
  | .invalidOrUnknown _ => -3
private def b7linked (income : Int) : Json :=
  Json.mkObj [("interestId", "v"), ("relationKind", "capitalLinkedEntity"), ("ownershipBp", (5000 : Nat)), ("linkedEntityNetIncome", toJson income)]
/- UIT 2026 S/ 5 500 (D.S. 301-2025-EF). D. Leg. 1269 art. 5: renta neta anual hasta 15 UIT (82 500) 10 %, más de 15 UIT
   29,50 %: 82 500 -> 8 250; 102 500 -> 8 250 + 29,5 % x 20 000 = 8 250 + 5 900 = 14 150.
   Art. 1 / 9.1: ingresos netos que no superen 1 700 UIT (9 350 000) en el ejercicio: 9 350 000 stays in the RMT,
   9 350 001 determines the tax under the Régimen General for the whole year. Art. 3 c): prior-year net income above
   1 700 UIT (9 350 001) excluded, 9 350 000 not. Art. 3 a): with a capital-linked entity the joint net income counts:
   1 000 000 + 8 350 000 = 9 350 000 stays, 1 000 000 + 8 350 001 is excluded. -/
-- provenance: statute (D. Leg. 1269 art. 5, via anchor anchor_PeGlobal_SharedWiring_uitOf)
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 82500 1000000 1000000)) == 8250
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 1000000 1000000)) == 14150
-- provenance: statute (D. Leg. 1269 arts. 1, 9.1, via anchor anchor_PeGlobal_SharedWiring_uitOf)
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 9350000 1000000)) == 14150
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 9350001 1000000)) == -1
-- provenance: statute (D. Leg. 1269 art. 3 c), via anchor anchor_PeGlobal_SharedWiring_uitOf)
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 1000000 9350000)) == 14150
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 1000000 9350001)) == -1
-- provenance: statute (D. Leg. 1269 art. 3 a), via anchor anchor_PeGlobal_SharedWiring_uitOf)
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 1000000 1000000 #[b7linked 8350000])) == 14150
#guard b7rmt (PeGlobal.SharedWiring.evaluatePe (b7co 102500 1000000 1000000 #[b7linked 8350001])) == -1
end B7Rmt
-- B7 statute tests: end
