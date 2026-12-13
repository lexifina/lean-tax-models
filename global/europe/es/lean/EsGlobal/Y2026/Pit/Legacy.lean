import EsGlobal.Y2026.Pit.Withholding
import ESTax.Legacy

-- Copied from the vendored 1.x `ESTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace ESTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# `estax`: contract JSONL in, contract JSONL out (euros with cents)

`estax [--separate|--joint] [file]` reads households (one JSON object per line) from the file or stdin.
Output lines follow `cmp/shared/CONTRACT.md`; money in euros with two decimals (the kernel's `Out` is whole units,
so the line is written here: kernel gap "cents output").
-/

namespace ESTax26
open TaxKernel Lean

def jc (c : Int) : Json := Json.num ⟨c, 2⟩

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
  -- Y2026 (builder 2)
  if y = 2026 then ["ejercicio 2026: SS tope máximo, MEI and solidaridad of Orden PJC/297/2026; the escalas unchanged; DA 61.ª updated by RDL 5/2026 art. 28 (BOE-A-2026-3810, effective from 1 January 2026); Madrid scale, mínimos and deductions (DLeg 1/2010 arts. 1, 2, 2 bis, 4, 14 and 18.1) were checked against the official BOE consolidation current through 10 July 2026; the operative text is identical to the version of 29 December 2025, so the existing Madrid parameters remain valid for both years. LIRPF art. 20 operative text was checked against held official 2025 and current 2026 versions and is identical; the 2025 parameters remain applicable, with art. 19.2 b)-e) expense inputs absent. LIRPF art. 7 letters ñ, u and x have 2026 amendments whose income categories are not separately represented. The new art. 68.6 rent deduction is not calculated because tenant rent and household housing-right inputs are absent. The 2025 withholding procedure remains unread"] else
  if y ≥ 2025 then [] else
  [s!"ejercicio {y}: scales, art. 20, Madrid mínimos and deductions (arts. 1, 2, 2 bis, 4, 14, 18.1) and the SS tope máximo and MEI are those of {y}; the withholding detail uses the 2025 AEAT procedure",
   "art. 81 (maternidad) applied with the 2023+ worker condition and without the pre-2023 limit of contributions accrued after the birth"]

def compute (force : Option Filing) (c : HouseholdLine) : Json :=
  let h := toHH c
  let r := assess h force
  let st := sumL (r.liqs.map Liq.stateTax)
  let md := sumL (r.liqs.map Liq.madridTax)
  let familyCredit := sumL (r.liqs.map Liq.famNum)
  let mixedParents := ESTax.cohabitingJointParents c
  let schedules := ESTax.scheduleFields c r.ss fun index full =>
    let member := h.member index
    ({member with fullYearFullTime := full} : Member).ss
  let employeeParts := ESTax.employeeSocialFields c.year h.n fun index =>
    let member := h.member index
    (ssOrdinaryPartsY member.yp member.sscBase member.hoursPerWeek member.contributionGroup member.fullYearFullTime,
      ssSolidaridadY member.yp member.sscBase)
  let mixedTotal := if h.under3 == 0 then some r.sepTotal else none
  let mixedParent := if force == some .joint && mixedTotal.isSome then mixedParents.head? else none
  let filingNotes := if h.memberFiledIndividually && mixedParents.isEmpty then [ESTax.individualFilingNote] else []
  let filingNotes := if r.jointWorkExpense.isSome then ESTax.jointWorkExpenseNote (force == some .joint) :: filingNotes else filingNotes
  let capNotes := if (List.range h.n).any (fun index => (h.familyCreditResult index).2) then [ESTax.familyContributionsNote] else []
  let capNotes := if h.n == 1 && h.kids.length ≥ 3 && h.worker 0 && h.declaredFamilyParts.isNone then ESTax.largeFamilyMonthsNote :: capNotes else capNotes
  let monthsUnknown := h.n == 1 && !h.married && h.kids.length == 2 && h.singleParentMonths.isNone && familyCredit > 0
  let monthNotes := if monthsUnknown then
    ["Art. 81 bis.1(c), .2: this estimate assumes twelve qualifying months. Supply esArt81bisSingleParentMonths (integer 0 to 12): months with two children without a right to maintenance, entitlement to their entire art. 58 minimum, and qualifying activity or benefits. The zero-month alternative changes only this credit."] else []
  let monthNotes := if h.kids.any (· ≤ 3) then ESTax.maternityCalendarNote :: monthNotes else monthNotes
  Json.mkObj [("id", Json.str c.id), ("country", Json.str "ES"), ("currency", Json.str "EUR"),
    ("incomeTax", jc st), ("surtaxes", Json.mkObj []), ("localIncomeTax", jc md),
    ("employeeSocial", jc r.ss), ("benefits", jc 0),
    ("detail", Json.mkObj (ESTax.jointWorkExpenseFields r.jointWorkExpense r.sepTotal ++ ESTax.mixedFilingFields mixedParents (r.liqs.map (·.cie)) mixedTotal mixedParent ++ (if monthsUnknown then [("combinedPitIfNoSingleParentCredit", jc (st + md + familyCredit))] else []) ++ [("region", Json.str "Madrid"), ("filing", Json.str (if mixedParent.isSome then "mixta" else r.filing.name)),
      ("totalIndividual", jc r.sepTotal),
      ("totalConjunta", match r.jointTotal with | some t => jc t | none => Json.null),
      ("returns", Json.arr (r.liqs.map liqJson).toArray),
      ("withholding", Json.arr ((List.range h.n).map fun i =>
        let w := withholding (h.whIn i)
        Json.mkObj [("situacion", Json.num ⟨(h.whIn i).sit, 0⟩), ("tipo", jc w.tipoBp), ("importe", jc w.importe)]).toArray),
      ("withholdingTotal", jc (sumL ((List.range h.n).map fun i => (withholding (h.whIn i)).importe)))] ++ schedules ++ employeeParts)),
    ("unsupported", Json.arr ((filingNotes ++ capNotes ++ monthNotes ++ unsupportedNotes ++ yearNotes c.year).map Json.str).toArray)]

def runLine (force : Option Filing) (line : String) : String :=
  match Json.parse line with
  | .error e => Json.compress (Json.mkObj [("error", Json.str s!"bad JSON: {e}")])
  | .ok j =>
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

partial def loop (force : Option Filing) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (runLine force t)
    o.flush
  loop force h o

end ESTax26

namespace ESTax26R

def legacyMain (args : List String) : IO UInt32 := do
  if args.contains "--version" then
    IO.println "{\"country\":\"ES\",\"name\":\"Spain (state + Comunidad de Madrid)\",\"currency\":\"EUR\",\"year\":\"2025\"}"
    return 0
  let force := if args.contains "--separate" then some ESTax26.Filing.separate
    else if args.contains "--joint" then some ESTax26.Filing.joint else none
  let files := args.filter fun a => !a.startsWith "--"
  let input ← match files with
    | p :: _ => do let h ← IO.FS.Handle.mk p .read; pure (IO.FS.Stream.ofHandle h)
    | [] => IO.getStdin
  ESTax26.loop force input (← IO.getStdout)
  return 0

end ESTax26R
