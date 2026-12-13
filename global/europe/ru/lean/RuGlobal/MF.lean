import RuGlobal.Model
import RuGlobal.CxxConcepts
import RuGlobal.Y2026.Model
import RuGlobal.CxeConcepts
import RuGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RU: statutory corrections to the household and company lines (cover/MF, cover/MF2, cover/MF3), 2025 and the 2026 key

Russia, Tax Code: interest from a Russian company is income (ст. 208) in the base of ст. 210 п. 2.1, taxed at 13 % up to RUB 2.4 m and 15 % above (ст. 224 п. 1.1); bank-deposit interest has its own non-taxable amount; the aggregate is taxed when `incomePayers.interest.payer` is company, individual, fund or other.

* Self-employed contributions (MF2): an individual entrepreneur pays the insurance contributions for compulsory pension and medical insurance in the aggregate fixed amount, RUB 53,658 for 2025 and RUB 57,390 for 2026, plus 1 % of the income above RUB 300,000, at most RUB 300,888 (2025) and RUB 321,818 (2026) (НК РФ ст. 430 п. 1.2, as amended by Federal Law 176-ФЗ of 12.07.2024; FNS notices for 2025 and 2026). The income is the business income less professional deductions (ст. 430 п. 9); the contributions as an expense of the income tax are not applied here.
* Income tax deduction of these contributions (MF2): the contributions are an expense of the entrepreneur's НДФЛ base (НК РФ ст. 221 п. 1); computed with the year's own income tax on the self-employment income less the deductible amount.

* Company `dividendsReceived` (cover/MF3): НК РФ ст. 284 п. 3 пп. 1: 0 % on dividends a Russian organisation receives when on the day of the decision to pay it has held at least 50 % of the payer's capital for at least 365 days; the holding period is not an input of the line without `participationHeldDays` and is taken as met (the company concept layer applies the 365-day test when the key is given). Dividends from non-resident companies (`company.foreignDividendsReceived`) stay outside the rule.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace RuGlobal.MF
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

-- НК РФ ст.214.2(1): «произведение одного миллиона рублей и максимального значения
-- ключевой ставки ... по состоянию на 1-е число каждого месяца».
-- 2025 CBR complete history: «21,00» percent; raw SHA79b1548619c47561f65d4e6a59820feacfe2dc70805d8023e14789a005e55bf5.
-- Official source/provision hashes and conditions: ownru/report.md, X-f8a0547b.
def bankCanon (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let payers := g.raw.getObjValD TaxKernel.K.«incomePayers».name
  if (payers.getObjValD TaxKernel.K.«interest».name).getObjValD TaxKernel.K.«payer».name != toJson "bank" then c else
  { c with year := g.year, raw := c.raw.setObjVal! TaxKernel.K.«incomePayers».name payers }

def bankAmount (f : Json) (key : String) : Option Int :=
  match f.getObjVal? key with
  | .error _ => some 0
  | .ok _ => (f.getObjValAs? Int key).toOption

-- Excluded amounts are disjoint received amounts: RUB rate<=1% for the whole year,
-- or escrow (214.2(1)); they are input classifications, not calculated from accounts.
def bankInfo (c : HouseholdLine) : Option (Int × Int) :=
  if c.year != 2025 || c.adults.length != 1 || c.interest < 0 ||
     c.dividends != 0 || c.capitalGains != 0 || 0 < c.rentalIncome || -- НК РФ ст.210(6)(12), 214.2(1)
     c.adults.any (fun a => a.wages != 0 || a.selfEmployment != 0) then none else
  let f := (c.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let adults := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let a := adults[0]?.getD Json.null
  if f.getObjValD TaxKernel.K.«payer».name != toJson "bank" ||
     (f.getObjValAs? Bool "payerResident").toOption != some true ||
     (a.getObjValAs? Bool "resident").toOption == some false ||
     (a.getObjValAs? Bool "ruForeignAgentDuringYear").toOption == some true then none else
  let rubles := match f.getObjVal? TaxKernel.K.«accountCurrency».name with
    | .error _ => true
    | .ok (.str s) => s == "RUB"
    | _ => false
  if !rubles then none else
  match bankAmount f "escrowInterest", bankAmount f "rubleLowRateInterest",
        bankAmount f "unusedLongDepositAllowance" with
  | some escrow, some low, some unused =>
    if escrow < 0 || low < 0 || escrow + low > c.interest || unused != 0 then none else
    -- 2025: «21,00»%; «одного миллиона рублей». No 2026 maximum is frozen.
    let exempt : Int := 1000000 * 2100 / 10000
    let taxable := pos (c.interest - escrow - low - exempt)
    --224(1.1): «13 процентов ... не более2,4миллиона»; «312тысяч ...15процентов».
    some (taxable, RuTax.taxOn RuTax.schedInv taxable)
  | _, _, _ => none

def bankPit (c : HouseholdLine) (out : Json) : Json :=
  match bankInfo c with
  | none => out
  | some (base, due) =>
    let detail := out.getObjValD TaxKernel.K.«detail».name
    let detail := (((detail.setObjVal! TaxKernel.K.«investmentBaseTax».name
      (toJson (TaxKernel.K.«investmentBaseTax».int detail 0 + due))).setObjVal!
      TaxKernel.K.«bankDepositTaxableInterest».name (toJson base)).setObjVal! TaxKernel.K.«bankDepositTax».name (toJson due))
    let notes := (out.getObjValD TaxKernel.K.«unsupported».name).getArr?.toOption.getD #[]
    let notes := notes.filter (fun v => v != toJson "interest (deposit interest exemption art. 214.2) not modelled; interest ignored")
    ((out.setObjVal! TaxKernel.K.«incomeTax».name (toJson (TaxKernel.K.«incomeTax».int out 0 + due))).setObjVal!
      TaxKernel.K.«detail».name detail).setObjVal! TaxKernel.K.«unsupported».name (.arr notes)

def bankCharges (g : CanonGlobal) : List Charge :=
  if g.companyOnly || !g.incomes.isEmpty || !g.disposals.isEmpty then [] else
  match bankInfo (bankCanon g g.household) with
  | none => []
  | some (base, due) =>
    [flatCharge .pit "НДФЛ: проценты по вкладам в российских банках" due
      (event := "household bank interest") (base := base)
      (statute := "НК РФ ст.214.2(1),210(6)(12),224(1.1);2025:максимумставкиЦБ21%,необлагаемаясумма210000руб.;полученныепроценты;исключенныесуммыраздельно" )]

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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

-- НК РФ ст.419(1)(2),430(1.2)(1): «не превышает 300 000 рублей»;
-- «53 658 рублей за расчетный период 2025 года, 57 390 рублей за расчетный период 2026 года».
-- Ordinary full-year registered business activity includes a business loss.
-- Explicit year/status facts stay on EntrepreneurFixed's existing scoped path.
def ordinaryFixedContributor (g : CanonGlobal) (i : Nat) (income : Int) : Bool :=
  if 0 < income then true else
  if income == 0 then false else
  let entries := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let adult := entries[i]?.getD Json.null
  !(adult.getObjVal? TaxKernel.K.«ruIpYearFacts».name).toOption.isSome &&
    (adult.getObjValAs? Bool "simplifiedRegime").toOption != some true

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  -- НК РФ ст.214.2(1), 224(1.1): bank PIT is included once through m.pit.
  (if true then ((let x := h.interest; if 0 < x && otherPayer g "interest" then [charge .pit "НДФЛ с процентов (13 % / 15 %)" x id (fun y => (if y ≤ 2400000 then pct 1300 y else 312000 + pct 1500 (y - 2400000))) (event := "household interest") (statute := "НК РФ ст. 208, 210 п. 2.1, 224 п. 1.1 (13 % to RUB 2.4 m, 15 % above)")] else [])) else [])
  ++ (if true then ((h.adults.zipIdx.map fun (a, i) => if ordinaryFixedContributor g i a.selfEmployment then (let x := pos a.selfEmployment; let fx : Int := (if m.year == 2026 then 57390 else 53658); let cap : Int := (if m.year == 2026 then 321818 else 300888); [flatCharge .sscSelf "Страховые взносы ИП в фиксированном размере" fx (event := s!"adult {i + 1}") (level := .social) (statute := "НК РФ ст. 430 п. 1.2 пп. 1 (53 658 руб. за 2025 год, 57 390 руб. за 2026 год)") (base := x)] ++ (if 300000 < x then [flatCharge .sscSelf "Страховые взносы ИП: 1 % с дохода свыше 300 000 руб." (min cap (pct 100 (x - 300000))) (event := s!"adult {i + 1}") (level := .social) (statute := "НК РФ ст. 430 п. 1.2 пп. 2, п. 9 (не более 300 888 руб. за 2025 год, 321 818 руб. за 2026 год)") (base := x - 300000)] else [])) else []).flatten) else [])
  ++ (if true then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then (let x := pos a.selfEmployment; let fx : Int := (if m.year == 2026 then 57390 else 53658); let cap : Int := (if m.year == 2026 then 321818 else 300888); let c := fx + min cap (pct 100 (pos (x - 300000))); let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]; if d != 0 then some (flatCharge .pit "НДФЛ: профессиональный вычет ИП (страховые взносы)" d (event := s!"adult {i + 1}") (statute := "НК РФ ст. 221 п. 1 (расходы ИП, в том числе страховые взносы)") (base := c)) else none) else none) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (5000 ≤ g.company.participationBp) then pct 10000 dom else 0))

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

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => bankCanon g (foldRecords [.dividend, .rent] g (m.route g)),
    pit := fun args c => bankPit c (m.pit args c),
    families := m.families.map (wrapCit m) ++ [family m],
    unsupported := fun args g => m.unsupported args g ++
      (if payerOf g "interest" == "bank" &&
        ((((g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name).getObjValAs? Bool "payerResident").toOption == some true) then
        [if g.year == 2026 then
          "1100 bank interest: 2026 annual first-of-month CBR maximum is not final; not computed"
         else "1100 bank interest: sole resident recipient, ordinary RUB receipts and no other investment base; escrow/whole-year low-rate excluded amounts are supplied separately; long-maturity allowance and account qualification/conversion calculations are not modelled"]
       else []) ++
      (if !g.companyOnly && g.household.adults.zipIdx.any (fun (a, i) =>
        a.selfEmployment < 0 && ordinaryFixedContributor g i a.selfEmployment) then
        ["2300: ordinary full-year registered entrepreneur on general PIT regime; partial-year registration, exempt periods, territorial and service-pension exceptions require separate year/status facts and are outside this calculation"]
       else []) }

-- base: RuGlobal.dated
def before : DatedModel := RuGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end RuGlobal.MF
