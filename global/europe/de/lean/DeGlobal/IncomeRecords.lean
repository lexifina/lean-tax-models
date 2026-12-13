import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Separately stated capital-income records in the annual assessment

EStG §2(1): "Der Einkommensteuer unterliegen" the listed income categories;
§20(1): "Zu den Einkünften aus Kapitalvermögen gehören"; §21(1): "Einkünfte
aus Vermietung und Verpachtung sind". The existing year's PIT already includes
interest, dividend and rent records through MF.foldRecords. This layer partitions
that unchanged annual tax between the household baseline and additional §20 records.
Rent remains in the baseline annual assessment under §21; its charge allocation
is outside this capital-income layer, not an exemption from income tax.
The full PIT, benefits, social contributions and tax total remain unchanged.

Official sources fetched/read 2026-11-26, recorded in owner
INCOME_RECORDS26_LAW_READY.json (URLs, version, hashes and conditions):
https://www.gesetze-im-internet.de/estg/__2.html
https://www.gesetze-im-internet.de/estg/__20.html
https://www.gesetze-im-internet.de/estg/__21.html
https://www.gesetze-im-internet.de/estg/__32d.html
https://www.gesetze-im-internet.de/solzg_1995/__4.html
Both 2025 and 2026 use their existing PIT calculations. No rate, allowance,
election or other legal figure is changed. Record ownership, relief conditions
and all existing assessment conventions are retained, not newly inferred.

The private routing field is derived from the actual records on every run; it
is never an eligibility input. The additional PIT detail states the counterfactual
household tax used solely to allocate charges, not a second assessment liability.
-/
namespace DeGlobal.IncomeRecords
open TaxKernel TaxKernel.Global Lean

def kinds : List IncomeKind := [.interest, .dividend]
def included (k : IncomeKind) : Bool := kinds.contains k
def recordAmount (g : CanonGlobal) (k : IncomeKind) : Int :=
  isum ((g.incomes.filter (fun i => i.kind == k)).map (·.amount))
def active (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    kinds.any (fun k => recordAmount g k != 0)

def privateKey : String := "_deIncomeRecordBaselineRaw"
def allocationKey : String := "deIncomeRecordBaselineForAllocation"
def eraseKey (j : Json) (key : String) : Json :=
  match j with
  | .obj fields => Json.mkObj (fields.toList.filter (fun p => p.1 != key))
  | _ => j

def baselineEntity (g : CanonGlobal) : CanonGlobal :=
  let raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (Json.arr
    (((TaxKernel.K.«incomes».arr g.raw).toList.filter (fun j => !included (parseIncome j).kind)).toArray))
  { g with incomes := g.incomes.filter (fun i => !included i.kind), raw := raw }

def routed (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let full := m.route g
  let raw := eraseKey full.raw privateKey
  if !active g then { full with raw := raw } else
    let base := m.route (baselineEntity g)
    { full with raw := raw.setObjVal! privateKey (eraseKey base.raw privateKey) }

def pit (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  let full := m.pit args c
  match c.raw.getObjVal? privateKey with
  | .ok raw =>
    match parseCanon raw with
    | .ok base => full.setObjVal! allocationKey (m.pit args base)
    | .error _ => full
  | .error _ => full

/-- Keep the decimal amounts supplied by the unchanged annual assessment. -/
def pitNumbers (j : Json) : Option (List JsonNumber) := do
  let .ok (.num income) := j.getObjVal? TaxKernel.K.«incomeTax».name | none
  let .ok (.num municipal) := j.getObjVal? TaxKernel.K.«localIncomeTax».name | none
  let .ok (.obj surtaxes) := j.getObjVal? TaxKernel.K.«surtaxes».name | none
  let surts ← surtaxes.toList.mapM fun (_, v) =>
    match v with
    | .num n => some n
    | _ => none
  pure (income :: municipal :: surts)

def decimalTotal (numbers : List JsonNumber) (exponent : Nat) : Int :=
  isum (numbers.map fun n => n.mantissa * (10 : Int) ^ (exponent - n.exponent))

/-- Align the exact JSON decimals, subtract, then use the existing whole-unit
ledger convention once. This is an allocation convention, not a statutory rate
or a change to the annual assessment's rounding. -/
def preciseDifference (full base : Json) : Option Int := do
  let f ← pitNumbers full
  let b ← pitNumbers base
  let exponent := (f ++ b).foldl (fun e n => max e n.exponent) 0
  let difference := decimalTotal f exponent - decimalTotal b exponent
  pure (numToInt (JsonNumber.mk difference exponent))

def pitTotal (m : GlobalModel) (j : Json) : Int :=
  isum (((m.pitCharges j).filter (fun c => c.oecd == .pit)).map (·.due))

/-- The rounding residual belongs to the household allocation. Preserve the
previous allocation if the ordinary flat income-tax line cannot receive it
without becoming negative, or if the decimal assessment is unavailable. -/
def recordDue (m : GlobalModel) (full base : Json) : Int :=
  let previous := pitTotal m full - pitTotal m base
  match preciseDifference full base with
  | none => previous
  | some amount =>
    let residual := previous - amount
    match (m.pitCharges base).filter (fun c => c.oecd == .pit) with
    | c :: _ =>
      if c.isId legacyIncomeTaxId && c.level == .central && c.bearer == .entity && c.due > 0 &&
        c.credit == 0 && c.base == c.due && c.relieved == c.due &&
        c.gross == c.due && c.due + residual >= 0 &&
        pitTotal m full == jsonIncomeTax full && pitTotal m base == jsonIncomeTax base then amount else previous
    | [] => previous

def pitCharges (m : GlobalModel) (j : Json) : List Charge :=
  match j.getObjVal? allocationKey with
  | .ok base =>
    let ordinary := (m.pitCharges base).filter (fun c => c.oecd == .pit)
    let residual := pitTotal m j - pitTotal m base - recordDue m j base
    -- Retain the legacy line identity used by the existing charge contract.
    let allocated := match ordinary with
      | [] => []
      | c :: cs =>
        if residual == 0 then ordinary else
          { c with base := c.base + residual, relieved := c.relieved + residual,
                   gross := c.gross + residual, due := c.due + residual } :: cs
    allocated ++ (m.pitCharges j).filter (fun c => c.oecd != .pit)
  | .error _ => m.pitCharges j

def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if !active g then [] else
    let base := m.route (baselineEntity g)
    -- A routed PIT household must remain readable before partitioning its charges.
    match parseCanon base.raw with
    | .error _ => []
    | .ok _ =>
      let full := m.pit args (m.route g)
      let baseline := m.pit args base
      let amount := isum (kinds.map (recordAmount g))
      [charge .pit "Einkommensteuer und Zuschläge auf zusätzliche Kapitaleinkünfte"
        amount id (fun _ => recordDue m full baseline) (event := "income records")
        (statute := "EStG §§2,20,21,32d; SolZG §§3,4: unchanged annual assessment; exact decimal additional-record increment rounded once to whole ledger units, with residual allocated to household income tax")]

def family (m : GlobalModel) : Family :=
  { name := "1100 separately stated capital-income records", covers := [.pit], run := fun args g _ => charges m args g }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := routed m, pit := pit m, pitCharges := pitCharges m, families := m.families ++ [family m] }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end DeGlobal.IncomeRecords
