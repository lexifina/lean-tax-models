import ESTax.Withholding
import TaxKernel.Keys

/-!
# `estax`: contract JSONL in, contract JSONL out (euros with cents)

`estax [--separate|--joint] [file]` reads households (one JSON object per line) from the file or stdin.
Output lines follow `cmp/shared/CONTRACT.md`; money in euros with two decimals (the kernel's `Out` is whole units,
so the line is written here: kernel gap "cents output").
-/

namespace ESTax
open TaxKernel Lean

def jc (c : Int) : Json := Json.num ⟨c, 2⟩

def employeeSocialFields (year count : Nat) (amounts : Nat → EmployeeOrdinaryParts × Int) : List (String × Json) :=
  if year != 2025 && year != 2026 then [] else
    let lines := (List.range count).map fun index =>
      let (parts, solidarity) := amounts index
      Json.mkObj [("adultNumber", toJson (index + 1)), ("commonContingencies", jc parts.commonContingencies),
        ("unemployment", jc parts.unemployment), ("vocationalTraining", jc parts.vocationalTraining),
        ("mei", jc parts.mei), ("solidarity", jc solidarity)]
    [("employeeSocialByAdult", Json.arr lines.toArray)]

def scheduleFields (c : HouseholdLine) (total : Int) (employee : Nat → Bool → Int) : List (String × Json) := Id.run do
  let adults := rawAdults c
  let amounts := (List.range adults.length).filterMap fun index => do
    let adult := adults.getD index Json.null
    let group := optionalGroupField adult "contributionGroup"
    guard (ordinaryPlanTaxpayer adult && centsField adult "wages" > 0 && centsField adult "pension" == 0 &&
      centsField adult "selfEmployment" == 0 && (adult.getObjVal? TaxKernel.K.«hoursPerWeek».name).isOk == false &&
      (adult.getObjVal? TaxKernel.K.«esFullYearFullTime».name).isOk == false &&
      ((adult.getObjVal? TaxKernel.K.«contributionGroup».name).isOk == false || group.any (· ≤ 7)))
    let current := employee index false
    let full := employee index true
    guard (current != full)
    return Json.mkObj [("adultNumber", toJson (index + 1)), ("contributionGroup", toJson group),
      ("householdEmployeeSocial", jc (total - current + full))] -- Annual contribution orders arts. 2.2 and 3: full-year monthly payroll only; the other adults retain their original schedules.
  return if amounts.isEmpty then [] else [("employeeSocialIfFullYearFullTime", Json.arr amounts.toArray)]

def jointWorkExpenseFields (assessment : Option JointWorkExpense) (individual : Int) : List (String × Json) :=
  match assessment with
  | none => []
  | some result => [("jointWorkExpenseArt19", Json.mkObj [
      ("memberExpensesInEstimate", jc result.memberExpenses), ("ordinaryExpense", jc result.ordinaryExpense),
      ("baseImponibleGeneral", jc result.generalBase), ("combinedJointTax", jc result.jointTax),
      ("lowerOfJointAndIndividual", jc (min individual result.jointTax))])]

def jointWorkExpenseNote (elected : Bool) : String :=
  if elected then "The requested joint return applies one ordinary employment expense under LIRPF arts. 19.2(f) and 84.2. The member-expense sum in detail.jointWorkExpenseArt19 is for comparison only." else
  "The joint estimate in totalConjunta and the filing comparison uses member-level ordinary employment expenses. For the joint calculation using one ordinary allowance under LIRPF arts. 19.2(f) and 84.2, see detail.jointWorkExpenseArt19. Individual returns are unchanged."

def mixedFilingFields (parents : List Nat) (grossState : List Int) (combined : Option Int)
    (selected : Option Nat) : List (String × Json) :=
  if parents.isEmpty then [] else [("mixedFiling", Json.mkObj [
    ("eligibleJointParents", toJson parents), ("selectedJointParent", toJson selected),
    ("jointBaseReduction", jc 0), -- LIRPF art. 84.2.4.º: «No se aplicará esta reducción cuando el contribuyente conviva con el padre o la madre».
    ("grossStateTaxByAdult", Json.arr (grossState.map jc).toArray), -- Art. 61.1.ª: «se prorrateará entre ellos por partes iguales»; los hijos representados no obtienen rentas.
    ("combinedPit", combined.elim Json.null jc),
    ("madridBirthAllocationAssessed", toJson combined.isSome)])]

def liqJson (l : Liq) : Json :=
  Json.mkObj [("baseImponibleGeneral", jc l.big), ("baseImponibleAhorro", jc l.bia), ("reduccionArt20", jc l.red20),
    ("reduccionPlanesPensiones", jc l.redPP), ("baseLiquidableGeneral", jc l.blg), ("baseLiquidableAhorro", jc l.bla),
    ("cuotaIntegraEstatal", jc l.cie), ("cuotaIntegraAutonomica", jc l.cia),
    ("donativosEstatal", jc l.donEst), ("donativosAutonomica", jc l.donAut),
    ("madridNacimiento", jc l.madNac), ("madridDosDescendientes", jc l.madFam2),
    ("cuotaLiquidaEstatal", jc l.cle), ("cuotaLiquidaAutonomica", jc l.cla), ("deduccionSMI_DA61", jc l.smi),
    ("maternidad_art81", jc l.maternidad), ("familiaNumerosa_art81bis", jc l.famNum),
    ("state", jc l.stateTax), ("madrid", jc l.madridTax)]

def unsupportedNotes : List String :=
  ["region fixed: Comunidad de Madrid (régimen común)",
   "selfEmployment taken as rendimiento neto de actividades económicas; RETA contributions not computed",
   "rentalIncome taken as net rendimiento del capital inmobiliario; art. 23.2 reducción only if rentalReductionPct given",
   "base del ahorro: interest, dividends and gains summed (art. 49 netting of losses not modelled)",
   "no universal cash child benefit in Spain (benefits = 0; IMV complemento de ayuda para la infancia is means-tested, not modelled)",
   "art. 81.2 guardería increment, art. 81 bis disability items, Madrid deductions other than arts. 4 and 14 not modelled",
   "employee SSC hourly minimum: if hoursPerWeek is absent, the model assumes min(40, max(1, round(40 × annual wages / annual SMI, 2))) and annualizes 52 weeks; if contributionGroup is absent, it uses the lowest listed hourly base (groups 4–11). Actual months, regime, salary components and groups 1–3 need inputs (grade C)"]

/-- Round 5: what is not year-specific for 2022-2024 (`Params.YP`). -/
def yearNotes (y : Nat) : List String :=
  if y ≥ 2025 then [] else
  [s!"ejercicio {y}: scales, art. 20, Madrid mínimos and deductions (arts. 1, 2, 2 bis, 4, 14, 18.1) and the SS tope máximo and MEI are those of {y}; the withholding detail uses the 2025 AEAT procedure"]

def compute (force : Option Filing) (c : HouseholdLine) : Json :=
  let h := toHH c
  let r := assess h force
  let st := sumL (r.liqs.map Liq.stateTax)
  let md := sumL (r.liqs.map Liq.madridTax)
  let familyCredit := sumL (r.liqs.map Liq.famNum)
  let mixedParents := cohabitingJointParents c
  let schedules := scheduleFields c r.ss fun index full =>
    let member := h.member index
    ({member with fullYearFullTime := full} : Member).ss
  let employeeParts := employeeSocialFields c.year h.n fun index =>
    let member := h.member index
    (ssOrdinaryPartsY member.yp member.sscBase member.hoursPerWeek member.contributionGroup member.fullYearFullTime,
      ssSolidaridadY member.yp member.sscBase)
  let mixedTotal := if h.under3 == 0 then some r.sepTotal else none
  let mixedParent := if force == some .joint && mixedTotal.isSome then mixedParents.head? else none
  let filingNotes := if h.memberFiledIndividually && mixedParents.isEmpty then [individualFilingNote] else []
  let filingNotes := if r.jointWorkExpense.isSome then jointWorkExpenseNote (force == some .joint) :: filingNotes else filingNotes
  let capNotes := if (List.range h.n).any (fun index => (h.familyCreditResult index).2) then [familyContributionsNote] else []
  let capNotes := if h.n == 1 && h.kids.length ≥ 3 && h.worker 0 && h.declaredFamilyParts.isNone then largeFamilyMonthsNote :: capNotes else capNotes
  let monthsUnknown := h.n == 1 && !h.married && h.kids.length == 2 && h.singleParentMonths.isNone && familyCredit > 0
  let monthNotes := if monthsUnknown then
    ["Art. 81 bis.1(c), .2: this estimate assumes twelve qualifying months. Supply esArt81bisSingleParentMonths (integer 0 to 12): months with two children without a right to maintenance, entitlement to their entire art. 58 minimum, and qualifying activity or benefits. The zero-month alternative changes only this credit."] else []
  let monthNotes := if 2023 ≤ c.year && c.year ≤ 2026 && h.kids.any (· ≤ 3) then maternityCalendarNote :: monthNotes else monthNotes
  let monthNotes := if c.year == 2022 && h.kids.any (· ≤ 3) then maternity2022Note :: monthNotes else monthNotes
  Json.mkObj [("id", Json.str c.id), ("country", Json.str "ES"), ("currency", Json.str "EUR"),
    ("incomeTax", jc st), ("surtaxes", Json.mkObj []), ("localIncomeTax", jc md),
    ("employeeSocial", jc r.ss), ("benefits", jc 0),
    ("detail", Json.mkObj (jointWorkExpenseFields r.jointWorkExpense r.sepTotal ++ mixedFilingFields mixedParents (r.liqs.map (·.cie)) mixedTotal mixedParent ++ (if monthsUnknown then [("combinedPitIfNoSingleParentCredit", jc (st + md + familyCredit))] else []) ++ [("region", Json.str "Madrid"), ("filing", Json.str (if mixedParent.isSome then "mixta" else r.filing.name)),
      ("totalIndividual", jc r.sepTotal),
      ("totalConjunta", match r.jointTotal with | some t => jc t | none => Json.null),
      ("returns", Json.arr (r.liqs.map liqJson).toArray),
      ("withholding", Json.arr ((List.range h.n).map fun i =>
        let w := withholding (h.whIn i)
        Json.mkObj [("situacion", Json.num ⟨(h.whIn i).sit, 0⟩), ("tipo", jc w.tipoBp), ("importe", jc w.importe)]).toArray),
      ("withholdingTotal", jc (sumL ((List.range h.n).map fun i => (withholding (h.whIn i)).importe)))] ++ schedules ++ employeeParts)),
    ("unsupported", Json.arr ((filingNotes ++ capNotes ++ monthNotes ++ unsupportedNotes ++ yearNotes c.year).map Json.str).toArray)]

def runLine (force : Option Filing) (line : String) (dated : Json → Option Json := fun _ => none) : String :=
  match Json.parse line with
  | .error e => Json.compress (Json.mkObj [("error", Json.str s!"bad JSON: {e}")])
  | .ok j =>
    if let some result := dated j then result.compress else
    match parseCanon j with
    | .error e => Json.compress (Json.mkObj [("error", Json.str e)])
    | .ok c =>
      let f := match force with
        | some f => some f
        | none => match c.str? "filing" with
          | some "joint" => some Filing.joint
          | some "separate" => some Filing.separate
          | _ => none
      Json.compress (compute f c)

partial def loop (force : Option Filing) (h o : IO.FS.Stream) (dated : Json → Option Json := fun _ => none) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (runLine force t dated)
    o.flush
  loop force h o dated

end ESTax

def legacyMainWith (dated : Lean.Json → Option Lean.Json) (args : List String) : IO UInt32 := do
  if args.contains "--version" then
    IO.println "{\"country\":\"ES\",\"name\":\"Spain (state + Comunidad de Madrid)\",\"currency\":\"EUR\",\"year\":\"2025\"}"
    return 0
  let force := if args.contains "--separate" then some ESTax.Filing.separate
    else if args.contains "--joint" then some ESTax.Filing.joint else none
  let files := args.filter fun a => !a.startsWith "--"
  let input ← match files with
    | p :: _ => do let h ← IO.FS.Handle.mk p .read; pure (IO.FS.Stream.ofHandle h)
    | [] => IO.getStdin
  ESTax.loop force input (← IO.getStdout) dated
  return 0

def legacyMain (args : List String) : IO UInt32 := legacyMainWith (fun _ => none) args
