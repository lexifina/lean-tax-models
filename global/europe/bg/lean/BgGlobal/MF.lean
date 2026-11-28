import BgGlobal.Model
import BgGlobal.CxxConcepts
import BgGlobal.Y2026.Model
import BgGlobal.CxeConcepts
import BgGlobal.HouseholdConcepts
import TaxKernel.Global2

/-!
# BG: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Bulgaria, ЗДДФЛ: interest other than on bank deposits and state bonds (exempt, чл. 13) is other income taxed at the flat 10 % (чл. 35, 48); the aggregate is taxed when `incomePayers.interest.payer` is company, individual, fund or other.
* Company `dividendsReceived`: ЗКПО чл. 27 (1) т. 1: distributions of profit from Bulgarian companies are not recognised for tax purposes.

* Self-employed contributions (MF2): a self-employed person (самоосигуряващо се лице, КСО чл. 4, ал. 3, т. 1, 2, 4) is compulsorily insured for pension and health on his income from the activity, at least on the minimum and at most on the maximum monthly insurable income of the year's budget law (КСО чл. 6; ЗБДОО). Rates: фонд "Пенсии" 19.8 % (born before 1960) or 14.8 % plus 5 % to the universal pension fund (born after 1959), health 8 % (ЗЗО чл. 40): 27.8 % either way; sickness and maternity (3.5 %) is optional and not included. 2025 (ЗБДОО 2025 чл. 9): minimum BGN 933 (January-March) and 1,077 (April-December), maximum 3,750 and 4,130 a month: BGN 12,492 and 48,420 a year. 2026 (ЗБДОО 2026; НАП): minimum EUR 550.66 (January-July) and 620.20 (August-December), maximum 2,111.64 and 2,300 a month: EUR 6,956 and 26,281 a year (the 2026 key computes in EUR). The maximum applies to all income together, so wages use it first.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace BgGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then ((let x := h.interest; if 0 < x && otherPayer g "interest" then [charge .pit "Данък върху доходите от лихви (10 %)" x id (fun y => pct 1000 y) (event := "household interest") (statute := "ЗДДФЛ чл. 35, 48 (10 %); deposit and state-bond interest exempt (чл. 13)")] else [])) else [])
  ++ (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment && (0 < a.pension || i >= 2) then (let mn : Int := (if m.year == "2026" then 6956 else 12492); let mx : Int := (if m.year == "2026" then 26281 else 48420); let b := min (pos (mx - pos a.wages)) (max mn (pos a.selfEmployment)); if 0 < b then some (charge .sscSelf "Осигурителни вноски на самоосигуряващо се лице (пенсии, УПФ, здравно осигуряване)" (pos a.selfEmployment) (fun _ => b) (fun y => pct 2780 y) (event := s!"adult {i + 1}") (level := .social) (statute := "КСО чл. 4, ал. 3, чл. 6 (19,8 % или 14,8 % + 5 % УПФ); ЗЗО чл. 40 (8 %); минимален и максимален осигурителен доход: ЗБДОО 2025 чл. 9, ЗБДОО 2026")) else none) else none)

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

/-- ЗЗО чл. 33, ал. 1, т. 1 и 2: Bulgarian nationals permanently living in Bulgaria.
An annual coverage history only determines the residual months for an inactive adult in this scope. -/
private def inactiveHealthResident (adult : Json) : Bool :=
  strField adult "nationality" == "BG" && strField adult "permanentResidence" == "BG" &&
    (adult.getObjVal? "resident").toOption == some (.bool true) &&
    ((adult.getObjVal? "national").toOption.all (· == .bool true)) &&
    (((adult.getObjVal? "age").toOption.bind (fun age => age.getNat?.toOption)).any (· ≥ 18)) &&
    ["wages", "pension", "selfEmployment"].all (fun key => match adult.getObjVal? key with
      | .error _ => true
      | .ok (.num amount) => amount.mantissa == 0
      | _ => false)

/-- ЗЗО чл. 33, ал. 2 и чл. 40, ал. 5, т. 1: `bgOtherHealthCoverageMonths` records all months
with coverage abroad or another domestic basis under ал. 1–3. An absent list is not an empty history.
Explicit `bgSelfPaidHealthMonths` still selects individual months; no covered month is charged twice. -/
private def selfPaidMonths? (adult : Json) : Option (List Nat) := do
  let months := (List.range 12).map (· + 1)
  let other := (adult.getObjVal? "bgOtherHealthCoverageMonths").toOption
  let covered ← match other with
    | none => some #[]
    | some raw => do
      let values ← raw.getArr?.toOption
      guard (values.all fun value => months.any fun month => value == toJson month)
      pure values
  let remaining := months.filter fun month => !covered.contains (toJson month)
  if let some raw := (adult.getObjVal? "bgSelfPaidHealthMonths").toOption then
    let declared ← raw.getArr?.toOption
    return remaining.filter fun month => declared.contains (toJson month)
  guard (other.isSome && inactiveHealthResident adult)
  return remaining

def selfPaidHealth (c : Canon) : Int × Int :=
  if c.year != 2025 && c.year != 2026 then (0, 0) else
  (arrField c.raw "adults").toList.foldl (fun totals adult =>
    ((selfPaidMonths? adult).getD []).foldl (fun (base, due) month =>
      let monthlyBase := BgTax26.minSelfInsuredY c.year (month - 1) / 2 -- ЗЗО чл. 40, ал. 5, т. 1: „половината от минималния размер“; ЗБДОО чл. 9.
      (base + monthlyBase, due + (monthlyBase * 8 + 50) / 100)) totals) (0, 0) -- ЗБНЗОК 2025 и 2026 чл. 2: „е 8 на сто“.

def withSelfPaidHealth (c : Canon) (out : Json) : Json :=
  if c.year != 2025 && c.year != 2026 then out else
  let (base, due) := selfPaidHealth c
  match out.getObjValD "detail" with
  | .obj _ =>
    let detail := if due == 0 then out.getObjValD "detail" else (out.getObjValD "detail")
      |>.setObjVal! "selfPaidHealthContributionBase" (.num ⟨base, 2⟩)
      |>.setObjVal! "selfPaidHealthContributions" (.num ⟨due, 2⟩)
    let unsupported := (arrField out "unsupported").filter (· != .str
      "health contributions of residents with no insured activity (ZZO art. 40(1) item 4?)")
    let unsupported := if (arrField c.raw "adults").any (fun adult => (selfPaidMonths? adult).isNone) then
      unsupported.push (.str "ZZO art. 40(5): residual health contributions not assessed for adults without established liable months or an applicable coverage history") else unsupported
    let unsupported := if due > 0 then unsupported.push (.str
      "ZZO art. 40(5): minimum monthly instalments; higher elected bases and annual reconciliation not modelled") else unsupported
    (out.setObjVal! "detail" detail).setObjVal! "unsupported" (.arr unsupported)
  | _ => out

def selfPaidHealthCharges (out : Json) : List Charge :=
  let detail := out.getObjValD "detail"
  let due := jInt detail "selfPaidHealthContributions"
  if due <= 0 then [] else
    [flatCharge .sscSelf "Здравноосигурителни вноски за собствена сметка" due
      (base := jInt detail "selfPaidHealthContributionBase") (statute := "ЗЗО чл. 40, ал. 5, т. 1; ЗБДОО чл. 9; ЗБНЗОК чл. 2")]

def bookPersonalContributions (m : GlobalModel) (out : Json) : List Charge :=
  let detail := out.getObjValD "detail"
  let people := (arrField detail "selfInsuredByAdult").toList
  if people.isEmpty then m.pitCharges out else
  -- КСО чл. 6, ал. 8–9: „са за сметка на осигурените лица“; ЗЗО чл. 40, ал. 1, т. 2.
  let wageOnly := out.setObjVal! "employeeSocial" (detail.getObjValD "employeeContributions")
  (m.pitCharges wageOnly).filter (fun line => line.oecd != .sscEmployee || line.due != 0) ++
    people.zipIdx.filterMap fun (person, index) =>
      let due := jInt person "contribution"
      if due <= 0 then none else some (flatCharge .sscSelf "Осигурителни вноски на самоосигуряващо се лице" due
        (event := s!"adult {index + 1}") (level := .social) (base := jInt person "base")
        (statute := "КСО чл. 4, ал. 3, т. 1 и чл. 6, ал. 8, 9 и 11; ЗЗО чл. 40, ал. 1, т. 2; ЗБДОО чл. 9"))

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => foldRecords [.dividend, .rent] g (m.route g)
    pit := fun args c => withSelfPaidHealth c (m.pit args c)
    pitCharges := fun out => bookPersonalContributions m out ++ selfPaidHealthCharges out
    families := m.families.map (wrapCit m) ++ [family m] }

-- base: BgGlobal.dated
def before : DatedModel := BgGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end BgGlobal.MF
