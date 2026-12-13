import CoGlobal.MF
import CoGlobal.Shared.LegalFacts
import CoGlobal.Shared.StatutoryOps
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.FamilyIds

/-!
# Colombia: Régimen Simple de Tributación — SIMPLE (`CoGlobal.SharedWiring`)

Implements Estatuto Tributario arts. 903, 904, 905 (nums. 1-5, Ley 2155 de 2021 art. 41) and 908 (nums. 1-2, Ley 2277
de 2022 art. 44; DIAN compilación oficial `co_et903.txt.gz`), with year-specific UVT (`49,799` in 2025 per DIAN Res.
000193/2024; `52,374` in 2026 per `CoGlobal.Y2026`):
* Shareholders must be exclusively natural persons resident in Colombia (`holderKind == "residentIndividual"`);
* Prior-year and current-year gross income strictly `< 100,000 UVT`, consolidating related enterprises proportionally
  under art. 905 (3) (other SIMPLE entities) and art. 905 (4) (`> 10 %` stake in non-SIMPLE entities), and 100 % under
  art. 905 (5) when a shareholder is manager/administrator (`manager == true`);
* Applies the unified gross-receipts SIMPLE rate of art. 908 num. 2 (`commerce`: 1.6 % `< 6,000 UVT`, 2.0 %
  `< 15,000 UVT`, 3.5 % `< 30,000 UVT`, 4.5 % `< 100,000 UVT`), less mandatory employer pension contributions paid in
  the year (`employerPensionPaid`, ET art. 903 par. 3 & art. 911, capped at the national SIMPLE component above the
  consolidated municipal ICA component).
-/

namespace CoGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def uvtOf (year : Nat) : Int := if year ≥ 2026 then 52374 else 49799

/-- ET art. 908 num. 2 (`commerce`) consolidated rate in basis points by annual gross receipts in UVT. -/
def simpleCommerceBp (uvt grossCop : Int) : Int :=
  if grossCop < 6000 * uvt then 160
  else if grossCop < 15000 * uvt then 200
  else if grossCop < 30000 * uvt then 350
  else 450

def periodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("grossReceipts", .integer (some 0) none),
    ("employerPensionPaid", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "grossReceipts", "employerPensionPaid"]
  [] [("periodStart", "periodEnd")] [] false

def interestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("holderKind", .string ["residentIndividual", "nonResidentIndividual", "legalEntity"]),
    ("targetRelation", .string ["thisCompanyOwner", "otherSimpleEntity", "otherRegularEntity"]),
    ("ownershipBp", .integer (some 0) (some 10000)),
    ("manager", .boolean),
    ("otherEntityGrossReceipts", .integer (some 0) none)
  ]
  ["interestId", "holderKind", "targetRelation", "ownershipBp", "manager", "otherEntityGrossReceipts"]
  [] [] [] false

def parseYear (s : String) : Option Nat :=
  match s.splitOn "-" with | ys :: _ => ys.toNat? | _ => none

inductive CoSimpleOutcome where
  | inactive
  | invalidOrUnknown (msg : String)
  | disqualified
  | eligible (grossBase simpleTax : Int)

def evaluateCo (g : CanonGlobal) : CoSimpleOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasP := hasField co "businessPeriods" && co.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasS := hasField co "businessStartedOn"
  let hasI := hasField co "businessInterests"
  if !hasP && !hasS && !hasI then .inactive
  else if !hasP || !hasS || !hasI || !hasField co "priorYearTotalReceipts" || !hasField co "businessActivity" then
    .invalidOrUnknown "SIMPLE (ET arts. 905-908) requires businessPeriods, businessStartedOn, businessInterests, priorYearTotalReceipts and businessActivity together"
  else
  let vp := validateRecord (.array periodShape 1 12 (some "periodStart")) (co.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat g.year) "company.businessStartedOn"
  let vi := validateRecord (.array interestShape 1 100 (some "interestId")) (co.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat g.year) "company.businessInterests"
  let vpr := validateRecord (.integer (some 0) none) (co.getObjValD TaxKernel.K.«priorYearTotalReceipts».name) (Int.ofNat g.year) "company.priorYearTotalReceipts"
  let va := validateRecord (.string ["commerce"]) (co.getObjValD TaxKernel.K.«businessActivity».name) (Int.ofNat g.year) "company.businessActivity"
  let issues := vp.issues ++ vs.issues ++ vi.issues ++ vpr.issues ++ va.issues
  if !issues.isEmpty then
    .invalidOrUnknown (String.intercalate "; " (issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let startY := (parseYear (TaxKernel.K.«businessStartedOn».str co)).getD g.year
  if startY > g.year then .invalidOrUnknown "businessStartedOn is after the tax year" else
  let periods := (TaxKernel.K.«businessPeriods».arr co).toList
  if periods.any (fun p => (parseYear (TaxKernel.K.«periodStart».str p)).getD 0 != g.year) then
    .invalidOrUnknown "all businessPeriods must lie in the assessment year"
  else
  let curGross := periods.foldl (fun n p => n + pos (TaxKernel.K.«grossReceipts».int p)) 0
  let curPens  := periods.foldl (fun n p => n + pos (TaxKernel.K.«employerPensionPaid».int p)) 0
  if curGross > pos g.company.turnover then
    .invalidOrUnknown "grossReceipts in businessPeriods exceed company.turnover"
  else
  let interests := (TaxKernel.K.«businessInterests».arr co).toList
  let owners := interests.filter (fun i => TaxKernel.K.«targetRelation».str i == "thisCompanyOwner")
  if owners.isEmpty then .invalidOrUnknown "at least one thisCompanyOwner record is required in businessInterests" else
  let badOwner := owners.any (fun i => TaxKernel.K.«holderKind».str i != "residentIndividual")
  -- Art. 905 (3), (4), (5) consolidated gross income from related entities
  let consolidatedAdd := interests.foldl (fun acc i =>
    let rel := TaxKernel.K.«targetRelation».str i
    let bp  := pos (TaxKernel.K.«ownershipBp».int i)
    let mgr := TaxKernel.K.«manager».bool i
    let r   := pos (TaxKernel.K.«otherEntityGrossReceipts».int i)
    if rel == "thisCompanyOwner" then acc
    else if mgr then acc + r
    else if rel == "otherSimpleEntity" && bp > 0 then acc + divR .down (r * bp) 10000
    else if rel == "otherRegularEntity" && bp > 1000 then acc + divR .down (r * bp) 10000
    else acc) 0
  let uvt := uvtOf g.year
  let cap100k := 100000 * uvt
  let priorRec := pos (TaxKernel.K.«priorYearTotalReceipts».int co)
  -- Strict "< 100.000 UVT" per ET art. 905 (2)
  if badOwner || (startY < g.year && priorRec + consolidatedAdd ≥ cap100k) || (curGross + consolidatedAdd ≥ cap100k) then
    .disqualified
  else
    let rateBp := simpleCommerceBp uvt curGross
    let grossSimple := divR .down (curGross * rateBp) 10000
    -- ET art. 903 par. 3: employer pension contributions credit cannot reduce consolidated ICA component (approx 0.7 % floor)
    let icaFloor := divR .down (curGross * 70) 10000
    let maxCredit := pos (grossSimple - icaFloor)
    let due := grossSimple - min curPens maxCredit
    .eligible curGross due

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if (f.id != some CoGlobal.FamilyIds.fam1200ImpuestoSobreLaRentaPersonasJurid) then f else
      { f with run := fun args g prev =>
          match evaluateCo g with
          | .eligible grossBase simpleTax =>
            let st := s!"Estatuto Tributario arts. 903, 905 (nums. 1-5, < 100.000 UVT), 908 num. 2 (Ley 2277 de 2022 art. 44: tarifa SIMPLE comercial sobre ingresos brutos, UVT {uvtOf g.year})"
            [charge .cit "Impuesto unificado bajo el Régimen Simple de Tributación — SIMPLE" grossBase id (fun _ => simpleTax) (statute := st)]
            ++ CoGlobal.Corporate.wht.charges g.company
          | _ => f.run args g prev }),
    unsupported := fun args g =>
      let base := m.unsupported args g
      match evaluateCo g with
      | .invalidOrUnknown msg => base ++ ["1200 Régimen SIMPLE (ET arts. 903-908) facts not modelled (grade C): " ++ msg]
      | _ => base }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end CoGlobal.SharedWiring
