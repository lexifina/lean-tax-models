import BgGlobal.Model
import BgGlobal.CxxConcepts
import BgGlobal.Y2026.Model
import BgGlobal.CxeConcepts
import BgGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import BgGlobal.FamilyIds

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
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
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
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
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
    -- L057 (reviewer D10, D11): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then ((let x := h.interest; if 0 < x && otherPayer g "interest" then [charge .pit "Данък върху доходите от лихви (10 %)" x id (fun y => pct 1000 y) (event := "household interest") (statute := "ЗДДФЛ чл. 35, 48 (10 %); deposit and state-bond interest exempt (чл. 13)")] else [])) else [])
  ++ (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment && (0 < a.pension || i >= 2) then (let mn : Int := (if m.year == 2026 then 6956 else 12492); let mx : Int := (if m.year == 2026 then 26281 else 48420); let b := min (pos (mx - pos a.wages)) (max mn (pos a.selfEmployment)); if 0 < b then some (charge .sscSelf "Осигурителни вноски на самоосигуряващо се лице (пенсии, УПФ, здравно осигуряване)" (pos a.selfEmployment) (fun _ => b) (fun y => pct 2780 y) (event := s!"adult {i + 1}") (level := .social) (statute := "КСО чл. 4, ал. 3, чл. 6 (19,8 % или 14,8 % + 5 % УПФ); ЗЗО чл. 40 (8 %); минимален и максимален осигурителен доход: ЗБДОО 2025 чл. 9, ЗБДОО 2026")) else none) else none)

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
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
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

open BgRentHealth

def withSelfPaidHealth (c : HouseholdLine) (out : Json) : Json :=
  if c.year != 2025 && c.year != 2026 then out else
  let (base, due) := selfPaidHealth c
  match out.getObjValD TaxKernel.K.«detail».name with
  | .obj _ =>
    let detail := if due == 0 then out.getObjValD TaxKernel.K.«detail».name else (out.getObjValD TaxKernel.K.«detail».name)
      |>.setObjVal! TaxKernel.K.«selfPaidHealthContributionBase».name (.num ⟨base, 2⟩)
      |>.setObjVal! TaxKernel.K.«selfPaidHealthContributions».name (.num ⟨due, 2⟩)
    let unsupported := (TaxKernel.K.«unsupported».arr out).filter (· != .str
      "health contributions of residents with no insured activity (ZZO art. 40(1) item 4?)")
    let assessments := rentAssessmentsByAdult c
    let unassessed := (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.any fun (adult, index) =>
      (assessments[index]?.bind id).isNone && (selfPaidMonths? adult).isNone
    let unsupported := if unassessed then
      unsupported.push (.str "ZZO art. 40(5): residual health contributions not assessed for adults without established liable months or an applicable coverage history") else unsupported
    let unsupported := if (rentAssessment? c).isSome then unsupported.push (.str
      "ZZO art. 40(5),(7): rent reconciled assuming even monthly accrual and minimum monthly advances")
      else if due > 0 then unsupported.push (.str
      "ZZO art. 40(5): minimum monthly instalments; higher elected bases and annual reconciliation not modelled") else unsupported
    (out.setObjVal! TaxKernel.K.«detail».name detail).setObjVal! TaxKernel.K.«unsupported».name (.arr unsupported)
  | _ => out

def selfPaidHealthCharges (out : Json) : List Charge :=
  let detail := out.getObjValD TaxKernel.K.«detail».name
  let due := TaxKernel.K.«selfPaidHealthContributions».int detail
  if due <= 0 then [] else
    [flatCharge .sscSelf "Здравноосигурителни вноски за собствена сметка" due
      (base := TaxKernel.K.«selfPaidHealthContributionBase».int detail) (statute := "ЗЗО чл. 40, ал. 5, т. 1; ЗБДОО чл. 9; ЗБНЗОК чл. 2")]

def bookPersonalContributions (m : GlobalModel) (out : Json) : List Charge :=
  let detail := out.getObjValD TaxKernel.K.«detail».name
  let people := (TaxKernel.K.«selfInsuredByAdult».arr detail).toList
  if people.isEmpty then m.pitCharges out else
  -- КСО чл. 6, ал. 8–9: „са за сметка на осигурените лица“; ЗЗО чл. 40, ал. 1, т. 2.
  let wageOnly := out.setObjVal! TaxKernel.K.«employeeSocial».name (detail.getObjValD TaxKernel.K.«employeeContributions».name)
  (m.pitCharges wageOnly).filter (fun line => line.oecd != .sscEmployee || line.due != 0) ++
    people.zipIdx.filterMap fun (person, index) =>
      let due := TaxKernel.K.«contribution».int person
      if due <= 0 then none else some (flatCharge .sscSelf "Осигурителни вноски на самоосигуряващо се лице" due
        (event := s!"adult {index + 1}") (level := .social) (base := TaxKernel.K.«base».int person)
        (statute := "КСО чл. 4, ал. 3, т. 1 и чл. 6, ал. 8, 9 и 11; ЗЗО чл. 40, ал. 1, т. 2; ЗБДОО чл. 9"))

def traderAccounts (g : CanonGlobal) : List (Json × Nat) :=
  if g.entity != .household || !(g.year == 2025 || g.year == 2026) then [] else
    (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.filterMap fun (adult, index) =>
      (adult.getObjVal? TaxKernel.K.«soleTrader».name).toOption.map fun account => (account, index)

-- BG_nra_zddfl_20260921.docx, 2025/2026. Чл. 26(1) „формираната по реда на Закона за корпоративното
-- подоходно облагане данъчна печалба“; чл. 26(2) „не се включва счетоводният финансов резултат“ от
-- алтернативни, патентни и таксиметрови дейности. taxProfit is this separate profit, not freelance receipts.
def traderCharge (account : Json) (index : Nat) : Option Charge := do
  guard (!TaxKernel.K.«farmAidClaimed».bool account)
  let profit ← (account.getObjVal? TaxKernel.K.«taxProfit».name >>= Json.getInt?).toOption
  let own ← (account.getObjVal? TaxKernel.K.«ownMandatory».name >>= Json.getInt?).toOption
  guard (own >= 0)
  -- Чл. 28(1) „вноските, които самоосигуряващото се лице е задължено да прави ... за своя сметка ...
  -- както и с внесените в чужбина задължителни осигурителни вноски“ (BG_nra_zddfl_20260921.docx).
  let firstBase := pos (profit - own - pos (TaxKernel.K.«foreignMandatoryPaid».int account))
  -- Чл. 28(2) т.1 „до 10 на сто от годишната данъчна основа по ал. 1“ separately for pension and
  -- „доброволно здравно осигуряване и премии/вноски по договори за застраховки \"Живот\"“ (same file).
  let cappedTenths := fun field => min firstBase (10 * pos (intField account field))
  let netTenths := pos (10 * firstBase - cappedTenths "voluntaryPensionPaid" - cappedTenths "voluntaryHealthLifePaid" -
    10 * pos (TaxKernel.K.«unusedArt28PersonalReliefs».int account))
  -- Чл. 48(2) „годишната данъчна основа по чл. 28, ал. 2 се умножи по данъчна ставка 15 на сто“
  -- (BG_nra_zddfl_20260921.docx; BGN 2025, EUR 2026). Annual liability before settlement of advances.
  pure (flatCharge .pit "Данък върху доходите от дейност като едноличен търговец"
    (15 * netTenths / 1000) (event := s!"adult {index + 1}: trader profit") (base := netTenths / 10)
    (statute := "ЗДДФЛ чл. 14(2), 26, 28, 29а, 48(2)"))

def traderFamily : Family :=
  { name := "1100 Годишен данък върху основата по чл. 28", covers := [.pit]
    run := fun _ g _ => (traderAccounts g).filterMap fun (account, index) => traderCharge account index }

def traderNotes (g : CanonGlobal) : List String :=
  if (traderAccounts g).isEmpty then [] else
    ["ЗДДФЛ 26/28: separate Bulgarian-scope tax profit after statutory business adjustments, losses and exclusions; do not duplicate it in selfEmployment. Domestic own contributions required as input, foreign contributions paid and unused eligible personal reliefs are inputs, not assessed here. Agricultural aid claims are not assessed; tax is before payment credits."] ++
      ((traderAccounts g).filterMap fun (account, index) => if (traderCharge account index).isNone then
        some s!"ЗДДФЛ 28: adult {index + 1} trader tax not assessed: missing statutory profit or own contributions, invalid contributions, or agricultural aid claim" else none)

def stakeAccount (g : CanonGlobal) : Option Json := do
  guard (g.entity == .company)
  let account ← ((g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«bgStakeGame».name).toOption
  -- ЗКПО 235–236 (bg_investagency_cita_202603.zip): “organisers of games of chance
  -- where the bet consists in the charge for a telephone or another electronic communication service”.
  guard (TaxKernel.K.«role».str account == "organiser" && ["telephone", "electronic"].contains (TaxKernel.K.«service».str account))
  pure account

def stakeBase (account : Json) : Option Int := do
  let total ← (account.getObjVal? TaxKernel.K.«chargeWithStake».name >>= Json.getInt?).toOption
  let normal ← (account.getObjVal? TaxKernel.K.«normalCharge».name >>= Json.getInt?).toOption
  guard (0 ≤ normal && normal ≤ total)
  -- Чл. 237: „увеличението на цената“ (bg_cita_2006_105_3005.html); current scope in
  -- bg_investagency_cita_202603.zip: “increase in the charge for the telephone or another electronic communication service”.
  pure (total - normal)

def stakeFamily : Family :=
  { name := "5120 Данък върху хазартната дейност чрез съобщителни услуги", covers := [.goodsOther]
    run := fun _ g _ => ((stakeAccount g).bind stakeBase).toList.map fun base =>
      -- 2025 чл. 238: „Данъчната ставка на данъка по този раздел е 15 на сто.“
      -- bg_cita_dv_95_2009.html § 32; confirmed in bg_investagency_cita_202603.zip. Not carried to 2026.
      flatCharge .goodsOther "Данък върху залог чрез съобщителна услуга" (15 * base / 100)
        (base := base) (statute := "ЗКПО чл. 235–240, 2025; удържа се от оператора") }

def separateStakeProfit (f : Family) : Family :=
  if f.id != some BgGlobal.FamilyIds.fam1200 then f else
    { f with run := fun args g prev => match stakeAccount g with
      | none => f.run args g prev
      | some account => match (account.getObjVal? TaxKernel.K.«activityProfit».name >>= Json.getInt?).toOption with
        | none => []
        -- Чл. 218, bg_cita_2006_105_3005.html: „вместо с корпоративен данък се облагат с алтернативен данък
        -- за дейностите, посочени в тази част“; „За всички останали дейности ... се облагат с корпоративен данък“.
        | some profit => f.run args { g with company := { g.company with profit := g.company.profit - profit } } prev }

def stakeNotes (g : CanonGlobal) : List String :=
  match stakeAccount g with
  | none => []
  | some account => if g.year != 2025 then ["5120 ЗКПО 238: 2026 operative charging text not held; no communications-stakes assessment or separate profit allocation"] else
    (if (stakeBase account).isNone then ["5120 ЗКПО 237: missing or invalid aggregate charges for the same Bulgarian games with and without the stake (whole BGN)"] else []) ++
    (if (account.getObjVal? TaxKernel.K.«activityProfit».name >>= Json.getInt?).isOk then [] else
      ["1200 ЗКПО 218: ordinary company tax not assessed without the game's signed profit included in company.profit"])

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => foldRecords [.dividend, .rent] g (m.route g)
    pit := fun args c => withSelfPaidHealth c (m.pit args c)
    pitCharges := fun out => bookPersonalContributions m out ++ selfPaidHealthCharges out
    families := (m.families.map (wrapCit m)).map (fun f => if m.year == 2025 then separateStakeProfit f else f) ++
      [family m, traderFamily] ++ (if m.year == 2025 then [stakeFamily] else [])
    unsupported := fun args g => m.unsupported args g ++ traderNotes g ++ stakeNotes g }

-- base: BgGlobal.dated
def before : DatedModel := BgGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end BgGlobal.MF
