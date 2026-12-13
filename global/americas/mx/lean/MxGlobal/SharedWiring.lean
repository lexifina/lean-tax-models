import MxGlobal.MF
import MxGlobal.Shared.LegalFacts
import MxGlobal.Shared.StatutoryOps
import TaxKernel.Keys
import TaxKernel.KeyRead
import MxGlobal.FamilyIds

/-!
# Mexico: RESICO turnover-history & ownership readers (`MxGlobal.SharedWiring`)

Source: Ley del Impuesto sobre la Renta (`mx/law/LISR.txt`, DOF 01-04-2024):
1. Individuals (`adult.businessPeriods[]`, `adult.businessStartedOn`, `adult.businessInterests[]`,
   `adult.priorYearQualifyingReceipts`): LISR arts. 113-E, 113-F, 113-G, 113-J (Régimen Simplificado de Confianza de
   Personas Físicas). Entry ceiling MXN 3,500,000 in prior year (annualised by 365 / active days when started in prior
   year, art. 113-E párr. 3); corporate-member/related-party exclusion (art. 113-E fr. I); following-month exit to
   general regime when cumulative cash receipts exceed MXN 3,500,000 during the year (art. 113-E párr. 4); annual
   5-bracket table (1.00 %–2.50 %, art. 113-F) when within MXN 3,500,000 all year.
2. Legal entities (`company.businessPeriods[]`, `company.businessStartedOn`, `company.businessInterests[]`,
   `company.priorYearTotalReceipts`): LISR arts. 206, 207, 208, 210, 212 (Régimen Simplificado de Confianza de Personas
   Morales). Resident legal entities constituted solely by natural persons without control of other mercantile companies
   and prior-year total income <= MXN 35,000,000; cash-basis fiscal profit taxed at the art. 9 30 % rate (art. 212),
   with excess over MXN 35,000,000 exiting from the following tax year (art. 206 párr. 2).
-/

namespace MxGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hhJson (g : CanonGlobal) : Json := g.household.raw
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def bpFloor (x r : Int) : Int := divR .down (pos x * r) 10000

/-- LISR art. 113-E párr. 5 monthly rate in basis points (100 = 1.00 %). -/
def resicoMonthlyBp (mCash : Int) : Int :=
  if mCash ≤ 25000 then 100
  else if mCash ≤ 50000 then 110
  else if mCash ≤ 83333 then 150
  else if mCash ≤ 208333 then 200
  else 250

/-- LISR art. 113-F párr. 1 annual rate in basis points (100 = 1.00 %). -/
def resicoAnnualBp (aCash : Int) : Int :=
  if aCash ≤ 300000 then 100
  else if aCash ≤ 600000 then 110
  else if aCash ≤ 1000000 then 150
  else if aCash ≤ 2500000 then 200
  else 250

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard resicoAnnualBp 300000 == 100 && resicoAnnualBp 700000 == 150 && resicoAnnualBp 3000000 == 250

def parseYMD (s : String) : Option (Nat × Nat × Nat) :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d => some (y, m, d)
    | _, _, _ => none
  | _ => none

def approxDaysRemainingInYear (m d : Nat) : Int :=
  let m0 := min 12 (max 1 m)
  let monthOffsets : List Nat := [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
  let dayOfYear := Int.ofNat (monthOffsets.getD (m0 - 1) 0 + max 1 d)
  max 1 (366 - dayOfYear)

/-! ## 1. Individual RESICO (`adult`) -/

def indivPeriodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("cashReceipts", .integer (some 0) none),
    ("deductibleExpenses", .integer (some 0) none),
    ("withheldByLegalEntities", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "cashReceipts", "deductibleExpenses", "withheldByLegalEntities"]
  [] [("periodStart", "periodEnd")] [] true

def indivInterestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("targetRelation", .string ["corporateMemberOrShareholder", "relatedParty", "none"]),
    ("ownershipBp", .integer (some 0) (some 10000)),
    ("relatedParty", .boolean)
  ]
  ["interestId", "targetRelation", "ownershipBp", "relatedParty"]
  [] [] [] false

inductive IndivResicoOutcome where
  | inactive
  | invalidOrUnknown (msg : String)
  | disqualified
  | activeYear (adultIdx : Nat) (resicoTax : Int) (resicoBase : Int) (generalNetProfitAfterExit : Int)

def evalAdultResico (year : Nat) (idx : Nat) (a : Json) : IndivResicoOutcome :=
  let hasP := hasField a "businessPeriods" && a.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasS := hasField a "businessStartedOn"
  let hasI := hasField a "businessInterests"
  let hasPr := hasField a "priorYearQualifyingReceipts"
  if !hasP && !hasS && !hasI then .inactive
  else if !hasP || !hasS || !hasI || !hasPr then
    .invalidOrUnknown s!"adult[{idx}]: RESICO requires businessPeriods, businessStartedOn, businessInterests and priorYearQualifyingReceipts together"
  else if hasField a "simplifiedRegime" || hasField a "businessRevenue" then
    .invalidOrUnknown s!"adult[{idx}]: conflicting legacy simplifiedRegime/businessRevenue with businessPeriods"
  else
  let vp := validateRecord (.array indivPeriodShape 1 12 (some "periodStart")) (a.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat year) s!"adults[{idx}].businessPeriods"
  let vs := validateRecord .date (a.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat year) s!"adults[{idx}].businessStartedOn"
  let vi := validateRecord (.array indivInterestShape 0 50 (some "interestId")) (a.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat year) s!"adults[{idx}].businessInterests"
  let vpr := validateRecord (.integer (some 0) none) (a.getObjValD TaxKernel.K.«priorYearQualifyingReceipts».name) (Int.ofNat year) s!"adults[{idx}].priorYearQualifyingReceipts"
  let issues := vp.issues ++ vs.issues ++ vi.issues ++ vpr.issues
  if !issues.isEmpty then
    .invalidOrUnknown (String.intercalate "; " (issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let (sy, sm, sd) := (parseYMD (TaxKernel.K.«businessStartedOn».str a)).getD (year, 1, 1)
  if sy > year then .invalidOrUnknown s!"adult[{idx}]: businessStartedOn is after the tax year" else
  let ps := (TaxKernel.K.«businessPeriods».arr a).toList
  if ps.any (fun p => match parseYMD (TaxKernel.K.«periodStart».str p) with | some (y, _, _) => y != year | none => true) then
    .invalidOrUnknown s!"adult[{idx}]: all businessPeriods must lie in the assessment year"
  else
  let sortedPs := ps.mergeSort (fun p1 p2 => decide (TaxKernel.K.«periodStart».str p1 ≤ TaxKernel.K.«periodStart».str p2))
  let interests := (TaxKernel.K.«businessInterests».arr a).toList
  let disqInterest := interests.any fun x =>
    (TaxKernel.K.«targetRelation».str x == "corporateMemberOrShareholder" && TaxKernel.K.«ownershipBp».int x > 0)
    || TaxKernel.K.«relatedParty».bool x || TaxKernel.K.«targetRelation».str x == "relatedParty"
  let priorRaw := pos (TaxKernel.K.«priorYearQualifyingReceipts».int a)
  -- Art. 113-E párr. 3: short prior year annualised by * 365 / activeDays
  let priorAnnualised :=
    if sy + 1 == year then
      let days := approxDaysRemainingInYear sm sd
      (priorRaw * 365 + days - 1) / days
    else priorRaw
  if disqInterest || (sy < year && priorAnnualised > 3500000) then
    .disqualified
  else
    -- Walk month by month for art. 113-E párr. 4 following-month exit
    let step := sortedPs.foldl (fun (cum, exited, mTax, mBase, postExitNet) p =>
      let cash := pos (TaxKernel.K.«cashReceipts».int p)
      let exp  := pos (TaxKernel.K.«deductibleExpenses».int p)
      let cum' := cum + cash
      if exited then
        (cum', true, mTax, mBase, postExitNet + pos (cash - exp))
      else if cum' > 3500000 then
        -- Month of exceedance remains in monthly RESICO; exit effective starting the FOLLOWING month!
        let rBp := resicoMonthlyBp cash
        (cum', true, mTax + bpFloor cash rBp, mBase + cash, postExitNet)
      else
        let rBp := resicoMonthlyBp cash
        (cum', false, mTax + bpFloor cash rBp, mBase + cash, postExitNet)) ((0 : Int), false, (0 : Int), (0 : Int), (0 : Int))
    let (totCash, exited, monthlySumTax, monthlyBase, postExitNet) := step
    if !exited then
      -- Full year within 3,500,000: art. 113-F annual rate applies on total annual cashReceipts
      let annTax := bpFloor totCash (resicoAnnualBp totCash)
      .activeYear idx annTax totCash 0
    else
      .activeYear idx monthlySumTax monthlyBase postExitNet

/-! ## 2. Corporate RESICO (`company`, LISR arts. 206-212) -/

def corpPeriodShape : Shape :=
  .object [
    ("periodStart", .date),
    ("periodEnd", .date),
    ("cashReceipts", .integer (some 0) none),
    ("cashDeductions", .integer (some 0) none),
    ("capitalInvestmentsPaid", .integer (some 0) none)
  ]
  ["periodStart", "periodEnd", "cashReceipts", "cashDeductions", "capitalInvestmentsPaid"]
  [] [("periodStart", "periodEnd")] [] true

def corpInterestShape : Shape :=
  .object [
    ("interestId", .string []),
    ("holderKind", .string ["individual", "legalEntity"]),
    ("ownershipBp", .integer (some 1) (some 10000)),
    ("controlsOtherCompany", .boolean),
    ("relatedParty", .boolean)
  ]
  ["interestId", "holderKind", "ownershipBp", "controlsOtherCompany", "relatedParty"]
  [] [] [] false

inductive CorpResicoOutcome where
  | inactive
  | invalidOrUnknown (msg : String)
  | disqualified
  | eligible (cashFiscalProfit : Int)

def evalCorpResico (g : CanonGlobal) : CorpResicoOutcome :=
  if g.entity != .company then .inactive else
  let co := coJson g
  let hasP := hasField co "businessPeriods" && co.getObjValD TaxKernel.K.«businessPeriods».name != .arr #[]
  let hasS := hasField co "businessStartedOn"
  let hasI := hasField co "businessInterests"
  let hasPr := hasField co "priorYearTotalReceipts"
  if !hasP && !hasS && !hasI then .inactive
  else if !hasP || !hasS || !hasI || !hasPr then
    .invalidOrUnknown "corporate RESICO (LISR art. 206) requires businessPeriods, businessStartedOn, businessInterests and priorYearTotalReceipts together"
  else
  let vp := validateRecord (.array corpPeriodShape 1 12 (some "periodStart")) (co.getObjValD TaxKernel.K.«businessPeriods».name) (Int.ofNat g.year) "company.businessPeriods"
  let vs := validateRecord .date (co.getObjValD TaxKernel.K.«businessStartedOn».name) (Int.ofNat g.year) "company.businessStartedOn"
  let vi := validateRecord (.array corpInterestShape 1 100 (some "interestId")) (co.getObjValD TaxKernel.K.«businessInterests».name) (Int.ofNat g.year) "company.businessInterests"
  let vpr := validateRecord (.integer (some 0) none) (co.getObjValD TaxKernel.K.«priorYearTotalReceipts».name) (Int.ofNat g.year) "company.priorYearTotalReceipts"
  let issues := vp.issues ++ vs.issues ++ vi.issues ++ vpr.issues
  if !issues.isEmpty then
    .invalidOrUnknown (String.intercalate "; " (issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  else
  let (sy, _, _) := (parseYMD (TaxKernel.K.«businessStartedOn».str co)).getD (g.year, 1, 1)
  if sy > g.year then .invalidOrUnknown "businessStartedOn is after the tax year" else
  let ps := (TaxKernel.K.«businessPeriods».arr co).toList
  if ps.any (fun p => match parseYMD (TaxKernel.K.«periodStart».str p) with | some (y, _, _) => y != g.year | none => true) then
    .invalidOrUnknown "all corporate businessPeriods must lie in the assessment year"
  else
  let owners := (TaxKernel.K.«businessInterests».arr co).toList
  let ownerBpSum := owners.foldl (fun n o => n + TaxKernel.K.«ownershipBp».int o) 0
  if ownerBpSum > 10000 then .invalidOrUnknown "sum of shareholder ownershipBp exceeds 10000" else
  let disqOwner := owners.any fun o =>
    TaxKernel.K.«holderKind».str o != "individual" || TaxKernel.K.«controlsOtherCompany».bool o || TaxKernel.K.«relatedParty».bool o
  let priorRec := pos (TaxKernel.K.«priorYearTotalReceipts».int co)
  if disqOwner || (sy < g.year && priorRec > 35000000) then
    .disqualified
  else
    let cashIn  := ps.foldl (fun n p => n + pos (TaxKernel.K.«cashReceipts».int p)) 0
    let cashDed := ps.foldl (fun n p => n + pos (TaxKernel.K.«cashDeductions».int p) + pos (TaxKernel.K.«capitalInvestmentsPaid».int p)) 0
    if cashIn > pos g.company.turnover then
      .invalidOrUnknown "cashReceipts in businessPeriods exceed company.turnover"
    else
      .eligible (pos (cashIn - cashDed))

/-! ## Wrapping the dated model -/

def evalHouseholdResico (g : CanonGlobal) : Except String (List (Nat × Int × Int × Int)) := do
  if g.entity == .company then return []
  let adults := (TaxKernel.K.«adults».arr (hhJson g)).toList
  let mut active : List (Nat × Int × Int × Int) := []
  for (a, idx) in adults.zipIdx do
    match evalAdultResico g.year idx a with
    | .inactive => pure ()
    | .disqualified => pure ()
    | .invalidOrUnknown msg => throw msg
    | .activeYear i rTax rBase postNet => active := active ++ [(i, rTax, rBase, postNet)]
  return active

def applyAdultSelfEmpOverride (g : CanonGlobal) (acts : List (Nat × Int × Int × Int)) : CanonGlobal :=
  if acts.isEmpty then g else
  let h := hhJson g
  let adults := (TaxKernel.K.«adults».arr h).toList
  let adults' := adults.zipIdx.map fun (a, i) =>
    match acts.find? (fun x => x.1 == i) with
    | some (_, _, _, postNet) => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson postNet)
    | none => a
  let h' := h.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'.toArray)
  match parseCanon h' with
  | .ok c => { g with household := c, raw := if hasField g.raw "household" then g.raw.setObjVal! TaxKernel.K.«household».name h' else h' }
  | .error _ => g

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      match evalHouseholdResico g with
      | .ok acts => m.route (applyAdultSelfEmpOverride g acts)
      | .error _ => m.route g,
    families := m.families.map (fun f =>
      if (f.id != some MxGlobal.FamilyIds.fam1200ImpuestoSobreLaRentaPersonasMoral) then f else
      { f with run := fun args g prev =>
          match evalCorpResico g with
          | .eligible cashProfit =>
            let co' : Company := { g.company with profit := cashProfit, addBacks := 0, exemptIncome := 0 }
            let g' : CanonGlobal := { g with company := co' }
            (f.run args g' prev).map fun ch =>
              if ch.oecd == .cit && ch.bearer == .entity then
                { ch with statute := "LISR arts. 206, 207, 208, 210, 212 (RESICO personas morales: utilidad fiscal en base a flujo de efectivo al 30 % del art. 9)" }
              else ch
          | _ => f.run args g prev }) ++ [
      { name := "1100 ISR Régimen Simplificado de Confianza (LISR arts. 113-E, 113-F)",
        covers := [],
        run := fun _ g _ =>
          match evalHouseholdResico g with
          | .ok acts =>
            acts.filterMap fun (_, rTax, rBase, postNet) =>
              if rTax ≤ 0 then none else
              let st := if postNet > 0 then
                  "LISR art. 113-E párrs. 4-5 (pagos mensuales definitivos RESICO hasta el mes de exceso sobre MXN 3,500,000; régimen general desde el mes siguiente)"
                else
                  "LISR arts. 113-E, 113-F, 113-J (declaración anual RESICO personas físicas 1.00 %-2.50 % sobre ingresos efectivamente cobrados)"
              some (flatCharge .pit "ISR Régimen Simplificado de Confianza (personas físicas)" rTax (base := rBase) (statute := st))
          | .error _ => [] }
    ],
    unsupported := fun args g =>
      let base := m.unsupported args g
      let eCo := match evalCorpResico g with
        | .invalidOrUnknown msg => ["1200 RESICO personas morales not modelled (grade C): " ++ msg]
        | _ => []
      let eHh := match evalHouseholdResico g with
        | .error msg => ["1100 RESICO personas físicas not modelled (grade C): " ++ msg]
        | .ok _ => []
      base ++ eCo ++ eHh }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end MxGlobal.SharedWiring

-- B7 statute tests: begin (pesos, 2026; expected values by arithmetic from the anchored LISR art. 113-E table (MxGlobal/Anchors.lean); not the model's output)
section B7Resico
open Lean
private def b7per (m : Nat) (cash : Nat) : Json :=
  let mm := if m < 10 then s!"0{m}" else toString m
  Json.mkObj [("periodStart", Json.str s!"2026-{mm}-01"), ("periodEnd", Json.str s!"2026-{mm}-28"), ("cashReceipts", toJson cash),
    ("deductibleExpenses", toJson (0 : Nat)), ("withheldByLegalEntities", toJson (0 : Nat))]
private def b7adult (cash : List Nat) : Json :=
  Json.mkObj [("age", toJson (40 : Nat)), ("businessPeriods", Json.arr ((cash.zipIdx.map fun (c, i) => b7per (i + 1) c).toArray)),
    ("businessStartedOn", Json.str "2020-01-01"), ("businessInterests", Json.arr #[]), ("priorYearQualifyingReceipts", toJson (1000000 : Nat))]
private def b7out (o : MxGlobal.SharedWiring.IndivResicoOutcome) : List Int :=
  match o with
  | .activeYear _ t b p => [t, b, p]
  | _ => []
/- LISR art. 113-E (monthly RESICO table): up to 25 000 pesos a month 1,00 %, to 50 000 1,10 %, to 83 333,33 1,50 %, to
   208 333,33 2,00 %, to 3 500 000 2,50 %; párr. 4: once the year's receipts exceed 3 500 000 the person leaves RESICO from
   the following month, the months so far taxed monthly. Receipts Jan-May 25 000 / 50 000 / 80 000 / 200 000 / 3 200 000
   (cumulative 3 555 000 in May): 250 + 550 + 1 200 + 4 000 + 80 000 = 86 000 on a base of 3 555 000, nothing after. -/
-- provenance: statute (LISR art. 113-E, via anchor anchor_A11_MxGlobal_SharedWiring_resicoMonthlyBp)
#guard b7out (MxGlobal.SharedWiring.evalAdultResico 2026 0 (b7adult [25000, 50000, 80000, 200000, 3200000])) == [86000, 3555000, 0]
end B7Resico
-- B7 statute tests: end
