import CzGlobal.Y2026.Pit.Social

-- Copied from the vendored 1.x `CzTax/Household.lean` by y2026/tools/pit_copy.py (namespace CzTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The canonical household, Czech law

Czech income tax is individual (no joint filing). The household elements are: the sleva na manžela (§ 35bb), the
choice of which parent claims each child (§ 35c odst. 9: only one per child and month), and the přídavek na dítě,
which tests the whole family's income (ZSSP § 17).

Contract mapping (state the conventions):
* `selfEmployment` is the § 7 dílčí základ (receipts − actual expenses) unless the Czech field `czSelfReceipts` is
  given, in which case expenses are the § 7 odst. 7 percentage `czExpenseRate` (80/60/40/30, default 60).
* `interest`, `dividends`: 15 % withheld at source, final (§ 36 odst. 2, § 8 odst. 1); `capitalGains` represents
  private listed-share sales satisfying the holding-period exemption (§ 4 odst. 1 písm. u)), including its exclusions.
  In 2026 these are exempt without a monetary cap (§ 4 odst. 3 then concerns cryptoassets only).
  Other year keys retain the existing 40 M Kč proceeds-as-gain convention. Investment income is split equally
  between married adults (contract convention). Use `czShortGains` for non-exempt short-held securities gains.
* `rentalIncome`: § 9, 30 % flat expenses; split equally between married adults.
* `pension`: statutory pension, exempt up to 36 × minimum wage (§ 4 odst. 1 písm. g)).
* `charitable`, `pensionContributions` (retirement products, paid evenly by month), `czMortgageInterest`: § 15,
  claimed by adult `czDeductionsBy` (default the first adult).
* Children: explicit `czChildClaimants` take precedence (§ 35c odst. 9). For 2022–2026 an unstated claim for minor
  children defaults to adult 0, or to the spouse if adult 0 can use none and the spouse can use the entire amount.
  For 2022–2024 this default applies to wage-only households. An inferred annual election in a wage-only
  household does not change the prior-quarter payroll proxy. The input order ranks the children.
* Regimes per adult (`czRegime`): "standard" (default), "pausal" (paušální daň, § 2a/§ 7a: only if eligible,
  otherwise standard with a note), "sro" (the business is a one-person s.r.o.: `selfEmployment` = the company's profit
  before the owner's pay; `czSroSalary` paid as wage; CIT 21 % and 15 % on the dividend; employer contributions and
  the owner's health insurance as a person without taxable income (ZPVZP § 3b) when no salary is paid).

Output: `incomeTax` = the persons' final PIT (bonus negative) + paušální daň + withheld tax + CIT (s.r.o.);
`employeeSocial` = employee and OSVČ contributions, plus for the s.r.o. regime the employer's contributions and the
owner's own health premium (so that net income stays gross − tax − contributions); `benefits` = přídavek na dítě.
-/

namespace CzTax26

inductive Regime | standard | pausal | sro
  deriving Repr, DecidableEq, Inhabited

structure Adult where
  age : Int := 40
  wages : Int := 0
  taxableCashGifts : Int := 0
  disposalBase : Int := 0
  disposalReceipts : Int := 0
  selfEmployment : Int := 0
  pension : Int := 0
  selfReceipts : Int := 0      -- czSelfReceipts (0 = selfEmployment is the profit)
  expenseRate : Int := 60      -- czExpenseRate
  regime : Regime := .standard -- czRegime
  pausalBand : Nat := 0        -- czPausalBand (0 = lowest eligible)
  sroSalary : Int := 0         -- czSroSalary
  stateInsured : Option Bool := none -- czStateInsured (none = decide from the household)
  dppMonthly : Int := 0        -- czDppMonthly (a dohoda o provedení práce at another employer, every month)
  dppInReturn : Bool := false  -- czDppInReturn (§ 36 odst. 6: include the DPP income in the return)
  deriving Repr, Inhabited

structure Child where
  age : Int := 0
  deriving Repr, Inhabited

structure Household where
  id : String := ""
  year : Int := 2025
  adults : List Adult := []
  married : Bool := false
  children : List Child := []
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  mortgageInterest : Int := 0           -- czMortgageInterest
  deductionsBy : Nat := 0               -- czDeductionsBy
  childClaimants : List Nat := []       -- czChildClaimants (per child; see householdPersons for the default)
  pridavekMonths : Int := 6             -- czPridavekMonths (2026: paid to 30 June 2026 at the latest, zákon č. 152/2025 Sb. čl. XIV)
  superdavkaMonths : Option Int := none -- czSuperdavkaMonths: zákon č. 151/2025 Sb. §§ 38–41 months (0..12); none = every month the law allows (2026: July–December after a transitional přídavek, § 91 odst. 1; else 12)
  shortGains : Int := 0                 -- czShortGains: § 10 gains on securities held ≤ 3 years (not exempt)
  coopPct : Int := 0                    -- czCoopPct: share (≤ 50 %) of adult 0's § 7 income given to the spouse (§ 13)
  dpsStateBonus : Bool := false         -- czDpsStateBonus: zákon č. 427/2011 Sb. §§ 12–14 (2026: 20 % of 500–1 699 Kč/mo, max 340 Kč/mo)
  dpsPayout : Int := 0                  -- czDpsPayout: ZDP § 8 odst. 1 písm. e), odst. 6, § 36 odst. 2 písm. k) (15 % WHT on payout gain)
  dpsPaidContributions : Int := 0       -- czDpsPaidContributions: paid participant and state contributions deducted under ZDP § 8 odst. 6
  /-- `cztax --oecd` (convention mode, never the default): the OECD's arithmetic (no monthly rounding, no base
  rounding), see `eeSocialOecd`, `eeHealthOecd` and `TaxIn.noRound`. -/
  oecd : Bool := false
  /-- `cztax --june30` (convention mode for the EUROMOD grids only; never the default). EUROMOD's policies are those
  of 30 June of the policy year: country report Y16_CR_CZ section 2.4 (Policy extensions: "Full Year Adjustment (FYA),
  allowing the user to choose between policies as of 30th June (extension off) or modelling annual policies (extension
  on) … The default for the baselines is off") and section 2.5 Table 2.5 (MLS amounts of 2022 effective from April and
  from July, "Change introduced in the model by using the FYA switch"); EUROMOD "Nowcasting prices" note (Feb 2025)
  sections 1.3–1.4. In 2022–2025 the only mid-year change of a parameter this model uses is the životní minimum of
  2022 (1 April and 1 July 2022, the přídavek na dítě test, ZSSP §§ 17–18); with the flag every month of 2022 uses the
  amounts in force on 30 June 2022 (the April amounts). Tax and contribution parameters have no mid-year change in
  2022–2025. -/
  june30 : Bool := false
  /-- `cztax --no-skolkovne` (convention mode for the EUROMOD grids only): switches off the `--oecd` assumption that
  the household pays kindergarten fees (§ 35bb). Country report Y16_CR_CZ section 2.7.6.1.1 (EUROMOD modelling): "Due to
  lack of data about the kindergarten costs, the corresponding tax credit is not simulated." -/
  noSkolkovne : Bool := false
  deriving Repr, Inhabited

/-- One adult's computed lines. -/
structure PersonOut where
  regime : Regime
  pausalBand : Nat
  seProfit : Int
  tax : TaxOut
  pit : Int             -- final PIT (or paušální daň)
  social : Int          -- employee + OSVČ social security
  health : Int          -- employee + OSVČ health
  sroCit : Int
  sroDividend : Int
  sroDivTax : Int
  sroEmployer : Int     -- employer social + health on the owner's salary
  sroOwnHealth : Int    -- ZPVZP § 3b premium of an owner with no salary
  personalHealth3b : Int -- ZPVZP § 3b: personal premium outside contributions on earnings
  netForBenefit : Int   -- ZSSP § 5 odst. 1 písm. a): income after expenses, contributions and tax
  workIncomeMonthly : Bool -- ZSSP § 18 odst. 2: work income in every month (zvýšená výměra)
  workWageMonthly : Int := 0   -- wages a month, for the month-by-month § 18 odst. 2 test (round 2)
  workOther : Bool := false
  deriving Repr

structure Result where
  persons : List PersonOut
  incomeTax : Int
  employeeSocial : Int
  benefits : Int
  withheld : Int
  pridavekEligible : Bool
  meansTestMonths : List Nat
  familyNetMonthly : Int
  zmFamily : Int
  notes : List String
  deriving Repr

def nth (l : List Int) (i : Nat) : Int := (l.drop i).headD 0

/-- Which adult claims child `k` (§ 35c odst. 9). -/
def claimant (h : Household) (k : Nat) : Nat :=
  match (h.childClaimants.drop k).head? with
  | some i => i
  | none => 0

/-- § 35c: the zvýhodnění claimed by adult `i`: each dependent child counts by its order among the household's
dependent children. LAW_FIX (reviewer B6 2026-12-12): ZDP § 35c odst. 1 ("15 204 Kč ročně na jedno dítě, 22 320 Kč ročně
na druhé dítě a 27 840 Kč ročně na třetí a každé další dítě"; "více vyživovaných dětí ... se posuzují ... dohromady")
and odst. 6 b) (dependent "až do dovršení věku 26 let"): a child aged 26 or more is not a dependent child and takes no
place in the order; was the child's position in the whole children list, so an adult child listed first moved the
others to the 22 320 / 27 840 amounts. -/
def childCreditsFor (h : Household) (i : Nat) : Int :=
  ((((List.range h.children.length).filter (fun k => (h.children.getD k default).age < 26)).zipIdx).filter
    (fun (k, _) => claimant h k = i)).foldl (fun s (_, r) => s + childCredit r) 0

def hasChildUnder3 (h : Household) : Bool := h.children.any (fun c => c.age < 3)

/-- Share of household investment / rental income attributed to each adult (equal split when married). -/
def shareOf (h : Household) (x : Int) (i : Nat) : Int :=
  if h.married && h.adults.length = 2 then (if i = 0 then x / 2 else x - x / 2) else (if i = 0 then x else 0)

/-- § 7 dílčí základ and receipts of an adult. -/
def seLinesOwn (a : Adult) : Int × Int :=
  if a.selfReceipts > 0 then (a.selfReceipts - flatExpenses a.selfReceipts a.expenseRate, a.selfReceipts)
  else (a.selfEmployment, pos a.selfEmployment)

/-- Existing band conditions evaluated at explicit receipts, also used before a §13 allocation. -/
def pausalBandAtReceipts (h : Household) (i : Nat) (a : Adult) (receipts : Int) : Nat :=
  -- ZDP §§4(1)(g),7a(1)(b)(4),10(1)(e): only the nonexempt regular pension counts.
  -- Both-year indexed sources and scope: owners/CZ/PENSION_LIMIT_LAW.md.
  let pensionOther := if h.year == 2025 || h.year == 2026 then
    pos (a.pension - (yearP h.year).pensionExempt) else 0
  let other := shareOf h h.rentalIncome i + pensionOther + a.taxableCashGifts + a.disposalReceipts
  -- ZDP §§6(4)(a),7a(1)(b): only separately withheld employment is compatible.
  -- Full-year DPP input; owned-year sources and conditions: owners/CZ/DPP_TAX_LAW.md.
  let dppOrdinary := (h.year == 2025 || h.year == 2026) && a.dppMonthly ≥ dppLimitY h.year
  if a.wages > 0 || dppOrdinary || other > 50000 then 0
  else
    let b := if a.pausalBand = 0 then pausalBandFor receipts a.expenseRate else a.pausalBand
    if b ≥ 1 && b ≤ 3 && receipts ≤ pausalLimit b a.expenseRate then b else 0

/-- § 13 odst. 3: a spolupracující manžel may receive at most 50 % of the income and expenses, and at most 540 000 Kč
of profit (45 000 Kč a month). The share actually given (profit, receipts). -/
def coopShare (h : Household) : Int × Int :=
  let a := h.adults.getD 0 default
  let (p, r) := seLinesOwn a
  if h.married && h.adults.length = 2 && h.coopPct > 0 && a.regime = .standard then
    let pct := min h.coopPct 50
    let sp := min (p * pct / 100) 540000
    let sr := if p > 0 then r * sp / p else r * pct / 100
    let recipient := h.adults.getD 1 default
    -- ZDP §13(4)(e), both owned years: "na a od poplatníka, jehož daň je rovna paušální dani".
    -- Test the provisional recipient receipts; a requested but ineligible regime stays ordinary.
    -- Official versions and full-year scope: owners/CZ/COOP_LAW.md.
    if (h.year == 2025 || h.year == 2026) && recipient.regime == .pausal &&
        pausalBandAtReceipts h 1 recipient ((seLinesOwn recipient).2 + sr) > 0 then (0, 0)
    else (sp, sr)
  else (0, 0)

/-- § 7 dílčí základ and receipts of adult `i` after the § 13 split. -/
def seLinesH (h : Household) (i : Nat) : Int × Int :=
  let a := h.adults.getD i default
  let (p, r) := seLinesOwn a
  let (sp, sr) := coopShare h
  if i = 0 then (p - sp, r - sr) else if i = 1 then (p + sp, r + sr) else (p, r)

def seLines (a : Adult) : Int × Int := seLinesOwn a

/-- ZDP § 35bb odst. 2 písm. b): the spouse's "vlastní příjem" (wages, self-employment profit, pension, own share of
investment income; benefits excluded under odst. 4). -/
def ownIncome (h : Household) (i : Nat) : Int :=
  let a := h.adults.getD i default
  pos a.wages + pos (seLinesH h i).1 + pos a.pension + pos a.sroSalary + 12 * pos a.dppMonthly + a.taxableCashGifts
    + shareOf h (h.interest + h.dividends + h.rentalIncome + h.capitalGains) i + a.disposalBase

/-- Paušální režim eligibility (§ 2a odst. 1 písm. b)–c), § 7a odst. 1 písm. b)): no employment, receipts within a
band, other (capital, rent) income at most 50 000 Kč besides withheld income. -/
def pausalBand (h : Household) (i : Nat) (a : Adult) : Nat :=
  pausalBandAtReceipts h i a (seLinesH h i).2

/-- ZVZP (Act No. 48/1997 Coll., version 2026-01-01) § 7 odst. 1:
- písm. b): "poživatele důchodů z důchodového pojištění" (pensioners);
- písm. k): "osoby osobně a řádně pečující alespoň o jedno dítě do 7 let věku, nejde-li o osoby
  uvedené v písmenu c) nebo d) nebo není-li dítě umístěno v zařízení s týdenním nebo celoročním
  pobytem; za takové osoby se považuje vždy pouze jedna osoba, a to buď otec nebo matka dítěte".
Effective 2026-01-01 the former two-children-under-15 category in písm. k) was repealed.
`czStateInsured` overrides. When omitted in a two-adult household with a qualifying care child,
the single § 7(1)(k) slot is assigned symmetrically to the adult not already state-insured
(pensioner/65+) or a minor, then without insured work/self-employment (non-OECD mode), then with
strictly lower total income (including pension), tie-breaking to `i = 1` only on an exact tie. -/
def stateInsured (h : Household) (i : Nat) (inferCare : Bool := true) : Bool :=
  let a := h.adults.getD i default
  match a.stateInsured with
  | some b => b
  | none =>
    let baseInsured (x : Adult) : Bool :=
      match x.stateInsured with
      | some b => b
      | none => decide (x.pension > 0) || decide (x.age ≥ 65)
    if baseInsured a then true
    else
      let hasCareChild :=
        if h.year ≥ 2026 then
          h.children.any (fun c => decide (c.age < 7))
        else
          h.children.any (fun c => decide (c.age < 7)) ||
            decide ((h.children.filter (fun c => decide (c.age < 15))).length ≥ 2)
      if !(inferCare && hasCareChild) then false
      else if h.adults.length = 1 then true
      else if h.adults.length = 2 then
        let otherIdx := if i = 0 then 1 else 0
        let o := h.adults.getD otherIdx default
        let nonCarer (x : Adult) : Bool := baseInsured x || decide (x.age < 18)
        let hasWork (idx : Nat) (x : Adult) : Bool :=
          let isSro := x.regime = .sro
          let sroS := if isSro then min (pos x.sroSalary) (pos x.selfEmployment) else 0
          let dppSmall := decide (x.dppMonthly > 0) && decide (x.dppMonthly < dppLimitY h.year)
          let wagesContrib := x.wages + sroS + (if dppSmall then 0 else 12 * pos x.dppMonthly)
          let (seP, seR) := seLinesH h idx
          let seProfit := if isSro then 0 else seP
          let seRec := if isSro then 0 else seR
          let band := if x.regime = .pausal then pausalBand h idx x else 0
          decide (wagesContrib > 0) || decide (seProfit ≠ 0) || decide (seRec > 0) || decide (band > 0)
        let totalInc (x : Adult) : Int :=
          let sroS := if x.regime = .sro then min (pos x.sroSalary) (pos x.selfEmployment) else 0
          pos x.wages + pos x.selfEmployment + pos x.selfReceipts + pos x.pension + sroS +
            12 * pos x.dppMonthly + pos x.taxableCashGifts + pos x.disposalBase
        if nonCarer a then false
        else if o.stateInsured == some false || nonCarer o then true
        else
          let wa := !h.oecd && hasWork i a
          let wo := !h.oecd && hasWork otherIdx o
          if !wa && wo then true
          else if wa && !wo then false
          else
            let ea := totalInc a
            let eo := totalInc o
            decide (ea < eo) ||
              (decide (ea = eo) &&
                (decide (a.wages < o.wages) || (decide (a.wages = o.wages) && decide (i = 1))))
      else false

private def personWithChildCredits (h : Household) (i : Nat) (credits : Int) : PersonOut :=
  let a := h.adults.getD i default
  let spouse := if i = 0 then 1 else 0
  let p := yearP h.year
  -- § 35ba odst. 1 písm. b) (2022, 2023: no condition on the children) / § 35bb odst. 2 (2024, 2025: a child under 3)
  let spouseCredit := h.married && h.adults.length = 2 && (!p.spouseNeedsChildUnder3 || hasChildUnder3 h)
    && decide (ownIncome h spouse ≤ spouseIncomeLimit)
    && decide ((coopShare h).1 = 0)  -- § 13 odst. 4 písm. c)
  let (seP, seR) := seLinesH h i
  let band := if a.regime = .pausal then pausalBand h i a else 0
  -- s.r.o.: company profit P, salary S, employer contributions, CIT, dividend
  let isSro := a.regime = .sro
  let sroP := if isSro then pos a.selfEmployment else 0
  let sroS := if isSro then min (pos a.sroSalary) sroP else 0
  let sroER := if isSro then erSocial sroS + erHealth sroS else 0
  let sroCitV := if isSro then cit (pos (sroP - sroS - sroER)) else 0
  let sroDiv := if isSro then pos (sroP - sroS - sroER - sroCitV) else 0
  let sroDivTax := withheld sroDiv
  -- DPP (ZDP § 6 odst. 4 písm. a)): up to the participation limit no contributions and a final 15 % withholding,
  -- unless the poplatník includes it in the return (§ 36 odst. 6); above it, ordinary wages.
  let dppSmall := decide (a.dppMonthly > 0) && decide (a.dppMonthly < dppLimitY h.year)
  let dppYear := 12 * pos a.dppMonthly
  -- ZDP §§36(2)(m),(3),38d(1): each monthly payment is separately rounded down.
  let dppFinal := if dppSmall && !a.dppInReturn then
    (if h.year == 2025 || h.year == 2026 then 12 * withheld (pos a.dppMonthly)
     else withheld dppYear) else 0
  let dppTaxed := if dppSmall then (if a.dppInReturn then dppYear else 0) else dppYear
  let wagesAll := a.wages + sroS + dppTaxed
  let wagesContrib := a.wages + sroS + (if dppSmall then 0 else dppYear)
  let seProfit := if isSro then 0 else seP
  let seRec := if isSro then 0 else seR
  let pensionTaxable := pos (a.pension - p.pensionExempt)
  let gains := shareOf h h.capitalGains i
  -- Y2026: ZDP § 4 odst. 1 písm. u), odst. 3, version 2026-01-01:
  -- "příjmů z úplatného převodu kryptoaktiva osvobozených podle odstavce 1 písm. zk)".
  -- The aggregate cap in 2026 applies to cryptoassets. `capitalGains` represents
  -- qualifying private long-held listed shares; it remains in ownIncome for spouse relief.
  -- Official URL, SHA-256 and scope: global/owners/CZ/LAW.md, cycle 2.
  let gainsTaxable := if h.year = 2026 then 0 else pos (gains - shareExemptCap)
  let rent := shareOf h h.rentalIncome i
  let rentBase := rent - rentExpenses rent
  let mine := h.deductionsBy = i
  let tin : TaxIn :=
    { wages := wagesAll, seProfit := seProfit, seReceipts := seRec, rentBase := rentBase,
      otherBase := pensionTaxable + gainsTaxable + shareOf h h.shortGains i + a.taxableCashGifts + a.disposalBase, -- ZDP § 5(3), § 10(1)(b),(n): §§ 7–10, not § 6.
      gifts := if mine then h.charitable else 0, mortgage := if mine then h.mortgageInterest else 0,
      retirement := if mine then h.pensionContributions else 0,
      spouseCredit := spouseCredit, childCredits := credits, noRound := h.oecd,
      thr23 := p.threshold23, bonusIncomeMinY := p.bonusIncomeMin,
      -- § 35bb (2022, 2023): `--oecd` only: the OECD's households pay kindergarten fees of at least the minimum wage
      -- for a child aged 3 to 6 (the statute mode has no fee input and claims nothing)
      extraSleva := if h.oecd && p.skolkovne && !h.noSkolkovne then
        p.minWage * ((List.range h.children.length).filter (fun k => claimant h k = i ∧
          3 ≤ (h.children.getD k default).age ∧ (h.children.getD k default).age ≤ 6)).length else 0 }
  let t := computeTax tin
  -- 155/1995 §9(6)(a),(8): "činnost zakládající účast na nemocenském pojištění".
  -- 48/1997 §5(a)(3), 592/1992 §3a(3)(b): an uninsured DPP is not the employee exception.
  -- Both 2025/2026: PIT return election does not establish insurance; DPP_SIDE_LAW.md.
  let side := if h.year == 2025 || h.year == 2026 then wagesContrib > 0 else wagesAll > 0
  let insured := stateInsured h i
  let eeSoc := if h.oecd then eeSocialOecdAt p.eeSocialRate p.socialCeiling wagesContrib
    else eeSocialAt p.eeSocialRate p.socialCeiling wagesContrib
  -- Act 48/1997 Sb. § 7(1)(k), § 7(2) and Act 592/1992 Sb. § 3(8)(d), § 3b (2026):
  -- State-insured status under § 7(1)(k) continues during employment (§ 7(2)) and exempts from
  -- the employee minimum base (§ 3(8)(d)); use the same `insured` predicate as `ownHealth` (§ 3b).
  -- Explicit `czStateInsured = false` turns off both exemptions consistently.
  let eeHea := if h.oecd then eeHealthOecdAt p.minWage (!insured) wagesContrib
    else eeHealthAt p.minWage (!insured) wagesContrib
  let eeBase := min (pos wagesContrib) p.socialCeiling
  let (pit, soc, hea) :=
    if band > 0 then
      if h.year == 2025 || h.year == 2026 then
        -- 589/1992 §§5b(3),7,14(3),(13): annual base, then premium rounded upward.
        -- First band: "35 % průměrné mzdy", "zvýšeného o 15 %"; 90/2026 II(5).
        -- 592/1992 §§3a(2),(5),2: "dvanáctinásobek 50 % průměrné mzdy".
        -- Both-year sources, fixed bands and conditions: owners/CZ/PAUSAL_LAW.md.
        let socMonthly := if band = 1 then bpCeil (bpCeil p.avgWage 3500) 11500
          else pausalSocialBase band
        let healthAnnual := if band = 1 then 6 * p.avgWage else pausalHealthYear band
        (pausalYearTax band + dppFinal, bpCeil (12 * socMonthly) seSocialRate,
          bpCeil healthAnnual healthRate)
      else
        (pausalYearTax band, 12 * bpCeil (pausalSocialBase band) seSocialRate,
          12 * bpCeil (pausalHealthYear band / 12) healthRate)
    else
      let seSoc := if seProfit ≠ 0 || seRec > 0 then seSocialY h.year seProfit side eeBase else 0
      -- ZPVZP § 3a odst. 3 písm. c), 2025/2026: "za kterou je plátcem pojistného stát",
      -- "pokud tyto skutečnosti trvají po celé rozhodné období" (§ 4 odst. 2: calendar year).
      -- Explicit czStateInsured=true attests that full-period status; inferred care is separate.
      -- §§ 3a(1), 2: "50 % daňového základu", "13,5 %", rounded up only on the premium.
      -- Official versions, hashes and conditions: global/owners/CZ/HEALTH_LAW.md.
      let seStateExempt := (h.year == 2025 || h.year == 2026) && a.stateInsured == some true
      let seHea := if seProfit ≠ 0 || seRec > 0 then
        (if seStateExempt then bpCeil (pos seProfit) (healthRate / 2)
         else if h.year == 2025 || h.year == 2026 then
           -- ZPVZP §§ 3a(1)-(2), 2(2): retain the half-base until final premium rounding.
           -- Annual minimum: "dvanáctinásobek 50 % průměrné mzdy"; no monthly-base ceiling here.
           -- Both-year sources and indexed average wages: owners/CZ/HEALTH_ROUNDING_LAW.md.
           let twiceBase := if side then pos seProfit else max (pos seProfit) (12 * p.avgWage)
           bpCeil twiceBase (healthRate / 2)
         else seHealthY h.year seProfit side) else 0
      (t.finalTax + dppFinal, eeSoc + seSoc, eeHea + seHea)
  -- ZPVZP § 3b: a person with no employment, no self-employment and not insured by the state pays 13,5 % of the
  -- minimum wage each month (osoba bez zdanitelných příjmů).
  let ownHealth := if wagesContrib ≤ 0 && seProfit = 0 && seRec = 0 && band = 0 && !insured && a.age ≥ 18
    then 12 * bpCeil p.minWage healthRate else 0
  -- ZSSP § 5 odst. 1 písm. a): income counted after expenses, contributions and the tax on it (capital income
  -- under ZDP § 8, e.g. dividends, is not in the list); a bonus is not income.
  let netB := pos wagesAll + (if dppTaxed = 0 then dppYear else 0) + pos seProfit + pos rentBase - soc - hea - pos pit
    - ownHealth
  let workMonthly := decide (wagesAll / 12 ≥ zmSingle) || seRec > 0 || band > 0 || a.pension > 0
  { regime := a.regime, pausalBand := band, seProfit := seProfit, tax := t, pit := pit, social := soc, health := hea,
    sroCit := sroCitV, sroDividend := sroDiv, sroDivTax := sroDivTax, sroEmployer := sroER,
    sroOwnHealth := if isSro then ownHealth else 0,
    personalHealth3b := if isSro then 0 else ownHealth,
    netForBenefit := netB, workIncomeMonthly := workMonthly,
    workWageMonthly := wagesAll / 12, workOther := seRec > 0 || band > 0 || a.pension > 0 }

def person (h : Household) (i : Nat) : PersonOut :=
  personWithChildCredits h i (childCreditsFor h i)

/-- ZSSP §§ 17–18 with the životní minimum of the family (NV 436/2022: the first adult, further adults, then the
children by age). Rozhodný příjem: the family's monthly net income (the yearly figure / 12; the statute uses the
previous calendar quarter, ZSSP § 6 písm. a)). -/
def zmFamily (h : Household) : Int :=
  let nA := h.adults.length
  (if nA ≥ 1 then zmFirst else 0) + (if nA ≥ 2 then zmAdult * (nA - 1) else 0)
    + (h.children.map (fun c => zmChild c.age)).foldl (· + ·) 0

/-- The family's životní minimum with one month's amounts (`zmP`, tests round 2). -/
def zmFamilyAt (h : Household) (z : ZmP) : Int :=
  let nA := h.adults.length
  (if nA ≥ 1 then z.first else 0) + (if nA ≥ 2 then z.adult * (nA - 1) else 0)
    + (h.children.map (fun c => z.child c.age)).foldl (· + ·) 0

/-- Act No. 586/1992 Coll. (ZDP, version 2026-01-01) § 35c(1)–(4), (6), (9):
"(9) Vyživuje-li dítě v jedné společně hospodařící domácnosti více poplatníků, může daňové
zvýhodnění uplatnit ve zdaňovacím období nebo v tomtéž kalendářním měsíci zdaňovacího období jen
jeden z nich."
When `czChildClaimants` is omitted in a 2026 two-adult household, pick symmetrically between
adult 0 and adult 1 to minimize combined household PIT (tie-breaking toward lower combined positive
PIT so sleva is preferred over bonus when combined PIT is equal). -/
private def householdPersons (h : Household) : List PersonOut :=
  let persons := (List.range h.adults.length).map (person h)
  match persons with
  | [first, second] =>
    if h.year == 2026 then
      if h.childClaimants.isEmpty && !h.children.isEmpty then
        let elected := { h with childClaimants := h.children.map fun _ => 1 }
        let filer := personWithChildCredits h 0 (childCreditsFor elected 0)
        let spouse := personWithChildCredits h 1 (childCreditsFor elected 1)
        let pit0 := first.pit + second.pit
        let pit1 := filer.pit + spouse.pit
        let posPit0 := pos first.pit + pos second.pit
        let posPit1 := pos filer.pit + pos spouse.pit
        if pit1 < pit0 || (pit1 == pit0 && posPit1 < posPit0) then
          [filer, spouse]
        else
          persons
      else persons
    else
      let wagesOnly := h.adults.all (fun adult => adult.selfEmployment == 0 && adult.selfReceipts == 0 &&
        adult.pension == 0 && adult.dppMonthly == 0 && adult.sroSalary == 0) &&
        h.interest == 0 && h.dividends == 0 && h.capitalGains == 0 && h.shortGains == 0 && h.rentalIncome == 0
      if (h.year == 2025 || (2022 ≤ h.year && h.year ≤ 2024 && wagesOnly)) &&
          -- ZDP §35c(1),(9): a child in the common household may be claimed by either parent, married or not
          h.childClaimants.isEmpty &&
          first.regime == .standard && second.regime == .standard &&
          h.children.all (fun child => decide (0 ≤ child.age ∧ child.age < 18)) &&
          first.tax.childSleva == 0 && first.tax.bonus == 0 && first.tax.bonusLost > 0 then
        let elected := { h with childClaimants := h.children.map fun _ => 1 }
        -- §35c(6),(9): elect the child credit only; the historical §35bb preschool-fee claimant is unchanged.
        let spouse := personWithChildCredits h 1 (childCreditsFor elected 1)
        if spouse.tax.childSleva + spouse.tax.bonus == first.tax.bonusLost then
          let filer := personWithChildCredits h 0 (childCreditsFor elected 0)
          -- ZDP §§38k(4),38ch(4); ZSSP §§5(3)(a),6(a): an annual election is not a payroll declaration.
          if wagesOnly then
            [{ filer with netForBenefit := first.netForBenefit }, { spouse with netForBenefit := second.netForBenefit }]
          else [filer, spouse]
        else persons
      else persons
  | _ => persons

def compute (h : Household) : Result :=
  let ps := householdPersons h
  -- ZDP § 8 odst. 1 písm. e), odst. 6; § 36 odst. 2 písm. k), odst. 3 (2026): 15 % final WHT on DPS payout net of paid contributions
  let dpsWht := if h.dpsPayout > 0 then withheld (pos (h.dpsPayout - pos h.dpsPaidContributions)) else 0
  let wht := withheld (h.interest + h.dividends) + dpsWht
  let pit := (ps.map (fun p => p.pit + p.sroCit + p.sroDivTax)).foldl (· + ·) 0
  let soc := (ps.map (fun p => p.social + p.health + p.sroEmployer + p.sroOwnHealth)).foldl (· + ·) 0
  let net := (ps.map (·.netForBenefit)).foldl (· + ·) 0
  let netM := net / 12
  let y := h.year
  let pY := yearP y
  let zm := zmFamilyAt h (zmP y (if h.june30 then 6 else 1))
  let kids := h.children.filter (fun c => c.age < 26)
  -- ZSSP §§ 17–18 month by month with that month's životní minimum (in 2022 it changed on 1 April and 1 July)
  let monthAmt (m : Nat) : Int :=
    let z := zmP y (if h.june30 then 6 else m)
    let ok := !kids.isEmpty && decide (netM * 100 ≤ zmFamilyAt h z * pridavekCoefPct)
    let raisedM := ps.any (fun q => decide (q.workWageMonthly ≥ z.single) || q.workOther)
    if ok then (kids.map (fun c => pY.pridavek raisedM c.age)).foldl (· + ·) 0 else 0
  -- 2026: a přídavek only as the transitional payment of an earlier award, January–June (152/2025 čl. XIV bod 1)
  let pridM : Nat := if y = 2026 then (max 0 (min (pridavekLastMonth2026 : Int) h.pridavekMonths)).toNat else 12
  let awards := (List.range pridM).map fun index => (index + 1, monthAmt (index + 1))
  let meansTestMonths := awards.filterMap fun (month, award) => if award > 0 then some month else none
  -- Zákon č. 427/2011 Sb. §§ 13–14 (2026): monthly DPS state bonus 20 % for 500–1 699 Kč/mo, 340 Kč/mo for ≥ 1 700 Kč/mo; none if old-age pensioner
  let dpsBonus :=
    if h.dpsStateBonus && (h.adults.head?.map (fun a => a.pension == 0) |>.getD false) then
      let m := pos h.pensionContributions / 12
      if m < 500 then 0 else if m < 1700 then 12 * (m * 20 / 100) else 12 * 340
    else 0
  -- Zákon č. 151/2025 Sb. §§ 7, 18, 38–41 (in force 2025-10-01): dávka státní sociální pomoci (bonus na dítě + pracovní bonus)
  let hasChildUnder4 := h.children.any (fun c => c.age < 4)
  let hasChildUnder7 := h.children.any (fun c => c.age < 7)
  -- § 14 odst. 1: in 2026 an employee (or DPP) is active only from the pay of 30 hours a month at the minimum wage
  let isWorkActive (a : Adult) : Bool :=
    (if y = 2026 then decide (a.wages ≥ 12 * sdpActiveMonthlyPay2026) else decide (a.wages > 0)) || a.selfEmployment > 0 ||
      a.selfReceipts > 0 || (if y = 2026 then decide (a.dppMonthly ≥ sdpActiveMonthlyPay2026) else decide (a.dppMonthly > 0)) ||
      a.sroSalary > 0
  let nonActiveNonAgeVuln := (h.adults.filter (fun a => !isWorkActive a && !(a.age > 68 || a.pension > 0))).length
  -- § 7 odst. 1 písm. e) and odst. 2: at most one parent caring for child < 4 (or single parent caring for child < 7) is vulnerable
  let careVulnSlots := if hasChildUnder4 || (h.adults.length == 1 && hasChildUnder7) then 1 else 0
  let allWorkOrVuln := nonActiveNonAgeVuln ≤ careVulnSlots
  let allVuln := h.adults.all (fun a => a.age > 68 || a.pension > 0) ||
    (h.adults.length == 1 && (hasChildUnder4 || hasChildUnder7))
  -- one month's dávka with the household životní minimum `zmM` (2026: that month's, `zmSdp2026`)
  let superAt (zmM : Int) : Int :=
    if !kids.isEmpty && zmM > 0 && allWorkOrVuln && netM ≤ 4 * zmM then
      let cd : Int := 10000 * zmM
      let childPerNum : Int :=
        if netM * 100 ≤ 143 * zmM then (if allVuln then 1000 else 500) * cd
        else if netM < 3 * zmM then 1000 * cd
        else 1000 * 10000 * (4 * zmM - netM)
      let childNum := childPerNum * kids.length
      -- § 40–41: pracovní bonus when work income > 0 and another component > 0
      let workM := netM
      let workNum : Int :=
        if childNum > 0 && workM > 0 then
          if netM * 100 ≤ 160 * zmM then 4000 * workM * zmM
          else
            let eNum := 100 * netM - 160 * zmM
            pos (40 * pos (100 * workM - eNum) - 30 * eNum) * zmM
        else 0
      (childNum + workNum + cd - 1) / cd
    else 0
  -- 2026: § 91 odst. 1: after a transitional přídavek the dávka starts in July at the earliest; it runs to December
  let superRoom : Int := if y = 2026 then (if pridM > 0 then 13 - (sdpFirstMonthAfterPridavek2026 : Int) else 12) else 12
  let superMonths := max 0 (min superRoom (h.superdavkaMonths.getD (if y = 2026 then superRoom else 0)))
  let ben :=
    if y = 2026 then
      (awards.map Prod.snd).foldl (· + ·) 0
        + ((List.range superMonths.toNat).map (fun i => superAt (zmFamilyAt h (zmSdp2026 (13 - superMonths.toNat + i))))).foldl (· + ·) 0
        + dpsBonus
    else (awards.map Prod.snd).foldl (· + ·) 0 * h.pridavekMonths / 12 + superAt zm * superMonths + dpsBonus
  let notes :=
    (if h.adults.any (fun a => a.regime = .pausal) && ps.any (fun p => p.regime = .pausal && p.pausalBand = 0)
      then ["czRegime pausal requested but not eligible (§ 2a): taxed in the standard regime"] else [])
    ++ (if y ≠ 2025 then [if y = 2026 then "tax year 2026: ZDP, ZPSZ and ZSSP of 2026 (Params.yearP); the minimum wage, DPP limit, OSVČ minimum bases, rozhodná částka and maximum base of 2026 (Params monitor block); the paušální režim uses the annual 2026 bases; the transitional přídavek keeps the 2025 životní minimum and amounts (152/2025 čl. XIV bod 1: 've stejné výši')" else s!"tax year {y}: ZDP, ZPSZ, ZSSP and the životní minimum of {y} (Params.yearP, zmP); OSVČ minimum bases, the paušální režim and the DPP limit are the 2025 values"] else [])
    ++ [if y = 2026 then "přídavek na dítě (ZSSP 117/1995, no new awards from 2025-10-01, zákon č. 152/2025 Sb.) only as the transitional payment of an earlier award, January–June 2026 (čl. XIV bod 1 písm. a): czPridavekMonths, default and at most 6); then the dávka státní sociální pomoci bonus na dítě and pracovní bonus (zákon č. 151/2025 Sb. §§ 38–41; § 91 odst. 1: from July 2026 for a přídavek recipient; czSuperdavkaMonths, default every month allowed) with the životní minimum of NV 361/2025 Sb. (January–September) and of 110/2006 Sb. §§ 2–3 as amended by 152/2025 čl. XLVIII (October–December); its housing and living components are not modelled"
        else "ZSSP 117/1995 přídavek na dítě applied for czPridavekMonths months (default 12, the OECD convention); from 2025-10-01 the zákon č. 152/2025 Sb. reform moved it toward the dávka státní sociální pomoci"]
  { persons := ps, incomeTax := pit + wht, employeeSocial := soc, benefits := ben, withheld := wht,
    pridavekEligible := !meansTestMonths.isEmpty, meansTestMonths := meansTestMonths,
    familyNetMonthly := netM, zmFamily := zm, notes := notes }

end CzTax26

-- B6 statute tests: begin (Kč, 2026; expected values by arithmetic from the anchored amounts (CzGlobal/Anchors.lean) and ZDP § 35c; not the model's output)
/- ZDP § 35c odst. 1 (e-Sbírka 586/1992 Sb. as of 1.1.2026): 15 204 Kč on one dependent child, 22 320 on the second,
   27 840 on the third and each further; the dependent children of a household are taken together; odst. 6: a child is
   dependent (vyživované) until 26 at most. One adult claiming everything:
   children 5, 8: 15 204 + 22 320 = 37 524; children 5, 8, 12: 65 364; children 5, 8, 12, 26: 65 364 (the 26-year-old is not
   a dependent child); children 30, 5, 8: 37 524 (the adult child takes no place in the order). -/
-- provenance: statute (ZDP § 35c odst. 1, 6, via anchor anchor_A11_CzTax26_childCredit)
#guard CzTax26.childCreditsFor { adults := [{}], children := [{ age := 5 }, { age := 8 }] } 0 == 37524
#guard CzTax26.childCreditsFor { adults := [{}], children := [{ age := 5 }, { age := 8 }, { age := 12 }] } 0 == 65364
#guard CzTax26.childCreditsFor { adults := [{}], children := [{ age := 5 }, { age := 8 }, { age := 12 }, { age := 26 }] } 0 == 65364
#guard CzTax26.childCreditsFor { adults := [{}], children := [{ age := 30 }, { age := 5 }, { age := 8 }] } 0 == 37524
-- B6 statute tests: end
