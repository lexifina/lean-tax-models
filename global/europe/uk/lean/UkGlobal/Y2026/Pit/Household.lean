import UkGlobal.Y2026.Pit.Person

-- Copied from the vendored 1.x `UkTax/Household.lean` by y2026/tools/pit_copy.py (namespace UkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The canonical household (contract `cmp/shared/CONTRACT.md`) under the UK rules

Individuals are taxed separately (there is no joint return). Mapping of the household totals:

* `interest`, `dividends`, `capitalGains`, `rentalIncome`: split equally between two adults (the first takes an
  odd pound). HMRC splits joint accounts equally (gov.uk/apply-tax-free-interest-on-savings: "HMRC will split the
  interest earned equally between the account holders"); jointly held assets of spouses are treated as held in
  equal shares for income tax (ITA 2007 s. 836).
* `charitable`: Gift Aid donations (the amount paid, s. 414), made by the adult with the larger income (the one who
  can use the relief).
* `pensionContributions`: gross personal pension contributions under relief at source (FA 2004 s. 192), the
  amount credited to the pension (the member pays 80 %), shared in proportion to relevant UK earnings.
* Two adults are partners for the child benefit charge whether or not married (ITEPA 2003 s. 681G(3)); only a
  married couple can make the marriage allowance election (s. 55C(1)(a)).
* Children under 20 are counted for child benefit (a child under 16, or a qualifying young person under 20 in
  approved education or training, SSCBA 1992 s. 142; dependants aged 16 to 19 are assumed to qualify).

Elections a couple makes are chosen to minimise the couple's income tax and capital gains tax: the marriage
allowance in either direction or none; the married couple's allowance when either was born before 6 April 1935
(here: aged 90 or more on 6 April 2025), claimed by the spouse with the higher net income (s. 46(2)(e)) with any
unused part transferred (s. 51); a blind spouse's unused allowance always transferred (s. 39).
-/

namespace UkTax26

structure Adult where
  age : Nat := 40
  wages : Int := 0
  selfEmployment : Int := 0
  pension : Int := 0
  blind : Bool := false
  /-- Not UK resident (`resident = false`); see `Person.nonResident`. -/
  nonResident : Bool := false
  /-- ITA 2007 s. 56(3)(za) met; see `Person.s56Condition`. -/
  s56Condition : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Household where
  id : String := ""
  year : Nat := 2025
  adults : List Adult := []
  married : Bool := false
  children : List Nat := []
  interest : Int := 0
  /-- The household's interest is paid by a company (top-level `incomePayers.interest.payer` = "company", or the
  household key `interestPayer`): ITA 2007 s. 874 deduction at the basic rate (20 % for 2026-27). -/
  interestByCompany : Bool := false
  /-- Whose the household's investment income is: 0 = held jointly (split equally: ITA 2007 s. 836, income from
  property held in the spouses' joint names is treated as theirs in equal shares); 1 or 2 = the income of that adult
  alone (household key `investmentTo`, or income records that all name one person). -/
  investmentTo : Nat := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  /-- Extension: the adults are Scottish taxpayers (`"region": "scotland"`). -/
  scottish : Bool := false
  /-- (30 Nov 2026): child benefit the line states as received in the tax year, pence (household key
  `childBenefit`, pounds; `childBenefitClaimed: false` = 0); −1 = not stated (the model's own amount, booked net in
  `benefits` as before). When stated, the High Income Child Benefit Charge is income tax under ITEPA 2003 s. 681B
  ("a person is liable to a charge to income tax") and is booked under 1100, the child benefit gross in `benefits`. -/
  cbStated : Int := -1
  deriving Repr, Inhabited

/-- The first adult's share of an amount split equally (it takes the odd pound). -/
def share1 (x : Int) : Int := x - x / 2
def share2 (x : Int) : Int := x / 2

/-- The persons of a household of one or two adults. -/
def persons (h : Household) : List Person :=
  match h.adults with
  | [a] =>
    [{ age := a.age, blind := a.blind, nonResident := a.nonResident, s56Condition := a.s56Condition,
       scottish := h.scottish, employment := a.wages, trading := a.selfEmployment,
       pension := a.pension, property := h.rentalIncome, interest := h.interest, dividends := h.dividends,
       interestDeducted := (if h.interestByCompany then pos h.interest * 200000 else 0),
       gains := h.capitalGains, giftAid := h.charitable, rasGross := h.pensionContributions }]
  | [a, b] =>
    let base (x : Adult) (k : Int → Int) : Person :=
      { age := x.age, blind := x.blind, nonResident := x.nonResident, s56Condition := x.s56Condition,
        scottish := h.scottish, employment := x.wages, trading := x.selfEmployment,
        pension := x.pension, property := k h.rentalIncome, interest := k h.interest, dividends := k h.dividends,
        interestDeducted := (if h.interestByCompany then pos (k h.interest) * 200000 else 0),
        gains := k h.capitalGains }
    let none0 : Int → Int := fun _ => 0
    let pa := base a (if h.investmentTo == 1 then id else if h.investmentTo == 2 then none0 else share1)
    let pb := base b (if h.investmentTo == 1 then none0 else if h.investmentTo == 2 then id else share2)
    -- Gift Aid by the adult with the larger total income
    let aGives := decide (pa.totalIncome ≥ pb.totalIncome)
    -- pension contributions in proportion to relevant UK earnings
    let ea := pos (a.wages + a.selfEmployment)
    let eb := pos (b.wages + b.selfEmployment)
    let pc := h.pensionContributions
    let ca := if ea + eb > 0 then pc * ea / (ea + eb) else share1 pc
    [{ pa with giftAid := if aGives then h.charitable else 0, rasGross := ca },
     { pb with giftAid := if aGives then 0 else h.charitable, rasGross := pc - ca }]
  | _ => []

/-- SSCBA 1992 s. 142 (child under 16, or qualifying young person under 20), see the module note. -/
def cbQualifies (age : Nat) : Bool := decide (age < 20)

/-- S.I. 2006/965 reg. 2(1): the enhanced rate for the eldest child, the other rate for each other child; for the
52 weeks of 2025-26 (pence). Reg. 2(2): partners living together get one enhanced rate between them. -/
def childBenefit (p : Params) (children : List Nat) : Int :=
  let k : Int := (children.filter cbQualifies).length
  if k = 0 then 0 else p.cbWeeks * (p.cbEnhancedWeekly + p.cbOtherWeekly * (k - 1))

/-- **ITEPA 2003 s. 681C**: the charge for adjusted net income `a` (pence) on child benefit `cb` (pence), in pence.
(2): the appropriate percentage is 100 %, or if less `(ANI − L) / X` %; (3): the child benefit total, the
percentage and the charge are each "rounded down to the nearest whole number". s. 681B(1)(a): no charge unless
adjusted net income "exceeds £60,000". -/
def hicbc (p : Params) (a cb : Int) : Int :=
  if a ≤ gbp p.hicbcThreshold then 0
  else
    let pct := min 100 ((a - gbp p.hicbcThreshold) / gbp p.hicbcStep)
    gbp (pct * (cb / 100) / 100)

/-- `--oecd` convention: child benefit for (days in the tax year)/7 weeks (pence, rounded half up): the weekly total
x 365 / 7 (366 / 7 in 2023-24, which contains 29 February 2024). -/
def childBenefitOecd (p : Params) (children : List Nat) : Int :=
  let k : Int := (children.filter cbQualifies).length
  if k = 0 then 0 else (2 * p.taxYearDays * (p.cbEnhancedWeekly + p.cbOtherWeekly * (k - 1)) + 7) / 14

/-- `--oecd` convention: the charge as the continuous share `(ANI − L) / (100 X)` of child benefit, capped at all of
it, rounded to the penny (no rounding of the percentage or of the charge, unlike s. 681C(3)). -/
def hicbcContinuous (p : Params) (a cb : Int) : Int :=
  if a ≤ gbp p.hicbcThreshold then 0
  else
    let num := min (a - gbp p.hicbcThreshold) (100 * gbp p.hicbcStep)
    (2 * cb * num + 100 * gbp p.hicbcStep) / (2 * 100 * gbp p.hicbcStep)

-- 2025-26: two children, 365/7 weeks of £43.30 = £2,257.79 (the statute's 52 Mondays: £2,251.60)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard childBenefitOecd p2025 [6, 11] = 225779 ∧ childBenefit p2025 [6, 11] = 225160
#guard hicbcContinuous p2025 (gbp 70000) 225779 = 112890 ∧ hicbcContinuous p2025 (gbp 90000) 225779 = 225779
#guard hicbcContinuous p2025 (gbp 60000) 225779 = 0

/-- s. 45 / 46: the married couple's allowance reduction (ticks) for a claimant with adjusted net income `a`
(pence): 10 % of £11,270 "reduced by half the excess" over £37,700, not below the minimum amount £4,360. -/
def mcaReduction (p : Params) (a : Int) : Int :=
  -- the amount in half-pence, then 10 % in ticks (pence × basis points): half-pence × rate / 2
  let amountHalfPence := max (2 * gbp p.mcaMinimum) (2 * gbp p.mcaAmount - pos (a - gbp p.mcaIncomeLimit))
  amountHalfPence * p.mcaRate / 2

/-- Born before 6 April 1935: aged 90 or more on 6 April 2025. -/
def bornBefore1935 (x : Person) : Bool := decide (x.age ≥ 90)

structure Option2 where
  name : String
  e1 : Elections
  e2 : Elections
  deriving Repr

/-- s. 39: the excess of a blind person's allowance over the remaining relievable income (net income less the
personal allowance), in whole pounds (rounded down). -/
def bpaExcess (p : Params) (x : Person) (r : PersonResult) : Int :=
  if x.blind then pos (p.blindAllowance - pos ((r.netIncome - gbp r.pa) / 100)) else 0

structure HouseholdResult where
  persons : List Person
  results : List PersonResult
  election : String
  childBenefit : Int
  hicbc : Int
  /-- Index of the adult liable to the child benefit charge, if any. -/
  hicbcPayer : Option Nat
  incomeTax : Int
  cgt : Int
  employeeSocial : Int
  benefits : Int
  unsupported : List String
  deriving Repr

def coupleTotal (rs : List PersonResult) : Int := (rs.map fun r => r.liability + r.cgt).foldl (· + ·) 0

def calcWith (p : Params) (rd : Reading) (xs : List Person) (es : List Elections) : List PersonResult :=
  (xs.zip es).map fun (x, e) => personCalc p rd x e

/-- The couple's elections and the results under them. -/
def chooseElections (p : Params) (rd : Reading) (h : Household) (xs : List Person) :
    String × List PersonResult :=
  match xs with
  | [x1, x2] =>
    if !h.married then ("none", calcWith p rd xs [{}, {}]) else
    let base := calcWith p rd xs [{}, {}]
    let (b1, b2) := match base with
      | [r1, r2] => (bpaExcess p x1 r1, bpaExcess p x2 r2)
      | _ => (0, 0)
    let e0 : Elections × Elections := ({ bpaReceived := b2 }, { bpaReceived := b1 })
    let noneRs := calcWith p rd xs [e0.1, e0.2]
    -- marriage allowance: valid only if the relinquishing spouse would pay no more than basic-rate tax with the
    -- reduced allowance (s. 55C(1)(c), (ca)) and the gaining spouse pays no more than basic-rate tax (s. 55B(2)(b),
    -- (ba)); otherwise there is no reduction and the allowance is not reduced.
    let ma (giverFirst : Bool) : Option (List PersonResult) :=
      if rd.peMaUnused then
        -- PolicyEngine: the partner's unused allowance, capped at 10 %, rounded up to £10; no reduction for the giver
        match noneRs with
        | [r1, r2] =>
          let g := if giverFirst then r1 else r2
          let unused := pos (g.pa - pos (g.netIncome / 100))
          let amt := 10 * ceilDiv (min unused (p.personalAllowance * p.maTransferRate / 10000)) 10
          if amt ≤ 0 then none else
          let es := if giverFirst then [e0.1, { e0.2 with maReceive := true, maAmount := some amt }]
                    else [{ e0.1 with maReceive := true, maAmount := some amt }, e0.2]
          let rs := calcWith p rd xs es
          match rs with
          | [q1, q2] => if (if giverFirst then q2 else q1).maReduction > 0 then some rs else none
          | _ => none
        | _ => none
      else
      let es := if giverFirst then [{ e0.1 with maGive := true }, { e0.2 with maReceive := true }]
                else [{ e0.1 with maReceive := true }, { e0.2 with maGive := true }]
      let rs := calcWith p rd xs es
      match rs with
      | [r1, r2] =>
        let (g, rcv) := if giverFirst then (r1, r2) else (r2, r1)
        if g.maRates && rcv.maRates && decide (rcv.maReduction > 0) then some rs else none
      | _ => none
    let mca : Option (List PersonResult) :=
      -- Y2026: born before 6 April 1935 = aged 91 or more on 6 April 2026
      if rd.peNoMca || !(if p.taxYear = "2026-27" then decide (x1.age ≥ 91) || decide (x2.age ≥ 91)
          else bornBefore1935 x1 || bornBefore1935 x2) then none else
      match noneRs with
      | [r1, r2] =>
        let firstClaims := decide (r1.netIncome ≥ r2.netIncome)
        let red := mcaReduction p (if firstClaims then r1.ani else r2.ani)
        let es1 := if firstClaims then [{ e0.1 with mcaReduction := red }, e0.2] else [e0.1, { e0.2 with mcaReduction := red }]
        let rs1 := calcWith p rd xs es1
        match rs1 with
        | [q1, q2] =>
          let used := if firstClaims then q1.mcaUsed else q2.mcaUsed
          let rest := red - used
          let es2 := if firstClaims then [{ e0.1 with mcaReduction := red }, { e0.2 with mcaReduction := rest }]
                     else [{ e0.1 with mcaReduction := rest }, { e0.2 with mcaReduction := red }]
          some (calcWith p rd xs es2)
        | _ => none
      | _ => none
    let opts : List (String × Option (List PersonResult)) :=
      [("marriage allowance 1→2", ma true), ("marriage allowance 2→1", ma false), ("married couple's allowance", mca)]
    opts.foldl (fun (best : String × List PersonResult) (o : String × Option (List PersonResult)) =>
      match o.2 with
      | some rs => if coupleTotal rs < coupleTotal best.2 then (o.1, rs) else best
      | none => best) ("none", noneRs)
  | _ => ("none", calcWith p rd xs (xs.map fun _ => {}))

def sumBy (rs : List PersonResult) (f : PersonResult → Int) : Int := (rs.map f).foldl (· + ·) 0

/-- Social Fund Winter Fuel Payment Regulations 2025 (SI 2025/969, England and Wales), for tax year 2026-27 (4 Dec 2026).
reg. 2: paid to a person who "in or before the qualifying week" (the week beginning on the third Monday in September,
21 September 2026) "has reached pensionable age" and is ordinarily resident in England or Wales; pensionable age is
taken as aged 66 or more (Pensions Act 1995 Sch. 4 para. 1; the rise to 67 from 6 May 2026 reaches few people by the
qualifying week). reg. 3, for a person with no relevant benefit and not in residential care (neither is modelled):
(1) under 80, £200; (2) under 80 and living with another person entitled, £100; (4) 80 or more, £300; (5) 80 or more
and living with an entitled person under 80, £200; (6) 80 or more and living with an entitled person of 80 or more,
£150. Pence. -/
def wfpEntitled (a : Adult) : Bool := decide (a.age ≥ 66) && !a.nonResident

def winterFuelPayment (a : Adult) (other : Option Adult) : Int :=
  if !wfpEntitled a then 0 else
  match other.filter wfpEntitled with
  | none => if a.age ≥ 80 then gbp 300 else gbp 200
  | some o => if a.age < 80 then gbp 100 else if o.age < 80 then gbp 200 else gbp 150

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard winterFuelPayment { age := 70 } none = 20000
#guard winterFuelPayment { age := 70 } (some { age := 72 }) = 10000
#guard winterFuelPayment { age := 82 } (some { age := 72 }) = 20000
#guard winterFuelPayment { age := 82 } (some { age := 85 }) = 15000
#guard winterFuelPayment { age := 82 } (some { age := 50 }) = 30000

/-- ITEPA 2003 s. 681I (inserted by Finance Act 2026 Sch. 10, for 2025-26 and later): P "is liable to a charge to
income tax" if entitled to a winter fuel payment for the qualifying week and P's "total income for the tax year exceeds
£35,000"; (3) the charge equals the payment; (4) none if P gets a relevant benefit (not modelled). Pence. -/
def winterFuelCharge (w : Int) (r : PersonResult) : Int := if r.totalIncome > gbp 35000 then w else 0

/-- The household's figures under the contract. -/
def householdCalc (p : Params) (rd : Reading) (h : Household) : HouseholdResult :=
  let xs := persons h
  let (election, rs) := chooseElections p rd h xs
  let cb := if h.cbStated ≥ 0 then h.cbStated
    else if rd.oecdCbAnnual then childBenefitOecd p h.children else childBenefit p h.children
  let hicbcF : Int → Int → Int := if rd.oecdHicbcContinuous then hicbcContinuous p else hicbc p
  -- s. 681B: the partner with the higher adjusted net income (the claimant if equal)
  let payer : Option Nat :=
    match rs with
    | [r] => if r.ani > gbp p.hicbcThreshold && cb > 0 then some 0 else none
    | [r1, r2] =>
      let i := if r2.ani > r1.ani then 1 else 0
      let a := if i = 1 then r2.ani else r1.ani
      if a > gbp p.hicbcThreshold && cb > 0 then some i else none
    | _ => none
  let charge : Int :=
    match payer, rs with
    | some 0, r :: _ => hicbcF r.ani cb
    | some 1, [_, r] => hicbcF r.ani cb
    | _, _ => 0
  let liab := sumBy rs fun r => ticksToPence r.liability
  let wfp : List Int :=
    if h.year ≠ 2026 || h.scottish then [] else
    match h.adults with
    | [a] => [winterFuelPayment a none]
    | [a, b] => [winterFuelPayment a (some b), winterFuelPayment b (some a)]
    | _ => []
  let wfpNet : Int := ((wfp.zip rs).map fun (w, r) => w - winterFuelCharge w r).foldl (· + ·) 0
  let ras := sumBy rs fun r => ticksToPence r.rasRelief
  let unsupported : List String :=
    (if h.adults.length = 0 || h.adults.length > 2 then ["households of other than one or two adults"] else [])
    -- Y2026: 2026 is modelled (p2026), Scottish 2026-27 limits included (reviewer 2026-12-01)
    ++ (if h.year < 2022 || (h.year > 2025 && h.year ≠ 2026) then [s!"tax year {h.year} not modelled; computed with the {p.taxYear} rules"] else [])
    ++ (if h.year ≠ 2025 && h.year ≠ 2026 && h.scottish then ["Scottish rates are modelled for 2025-26 and 2026-27 only; rest-of-UK rates used"] else [])
    ++ (if h.year = 2024 && h.capitalGains > 0 then ["CGT 2024-25: rates changed on 30 October 2024 (10/20 % to 18/24 %); the earlier rates are used"] else [])
    ++ (if h.adults.any (fun a => decide (a.age ≥ 66)) && (h.year ≠ 2026 || h.scottish) then
          ["winter fuel payment and its charge (Finance Act 2026 Sch. 10) not modelled"] else [])
    ++ (if h.capitalGains < 0 then ["capital losses (carried forward) not modelled"] else [])
    ++ (if xs.any (fun x => decide (x.rasGross > 60000)) then ["pension annual allowance charge not modelled"] else [])
  { persons := xs, results := rs, election, childBenefit := cb, hicbc := charge, hicbcPayer := payer,
    incomeTax := liab - ras,
    cgt := sumBy rs fun r => ticksToPence r.cgt,
    employeeSocial := sumBy rs fun r => ticksToPence (r.class1 + r.class4),
    -- Y2026 (4 Dec 2026): the winter fuel payment, net of its charge (booked like the model's own child benefit net of
    -- the HICBC); 2026-27 in England and Wales only (Scotland pays the Pension Age Winter Heating Payment instead)
    benefits := (if h.cbStated ≥ 0 then cb else cb - charge) + wfpNet,
    unsupported }

end UkTax26

-- B2 statute tests: begin (2025-26, p2025; pence, tax in ticks = pence x basis points; expected values hand-computed from the 2025-26 figures quoted in Params.lean / Person.lean; not the model's output)
-- provenance: statute (ITA 2007 s. 35(1) personal allowance £12,570, (2) "reduced by one-half of the excess" over £100,000; s. 10 basic rate limit £37,700; ss. 6-7 rates 20 / 40 / 45 per cent; higher rate limit £125,140, quoted): employment £12,570 / £12,571 / £50,270 / £50,271 / £125,140 / £125,141
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 12570 } {}).liability == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 12571 } {}).liability == 200000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 50270 } {}).liability == 7540000000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 50271 } {}).liability == 7540400000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 125140 } {}).liability == 42516000000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 125141 } {}).liability == 42516450000
#guard UkTax26.personalAllowance UkTax26.p2025 (UkTax26.gbp 100000) == 12570
#guard UkTax26.personalAllowance UkTax26.p2025 (UkTax26.gbp 100002) == 12569
#guard UkTax26.personalAllowance UkTax26.p2025 (UkTax26.gbp 125138) == 1
#guard UkTax26.personalAllowance UkTax26.p2025 (UkTax26.gbp 125140) == 0
-- provenance: statute (ITA 2007 s. 12 starting rate for savings £5,000 at 0 %, s. 12A personal savings allowance £1,000 for a basic rate taxpayer, s. 13A dividend allowance £500, s. 8 dividend ordinary rate 8.75 per cent, quoted): interest only £18,570 / £18,571; dividends only £13,070 / £13,071
#guard (UkTax26.personCalc UkTax26.p2025 {} { interest := 18570 } {}).liability == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { interest := 18571 } {}).liability == 200000
#guard (UkTax26.personCalc UkTax26.p2025 {} { dividends := 13070 } {}).liability == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { dividends := 13071 } {}).liability == 87500
-- provenance: statute (TCGA 1992 s. 1K(2) annual exempt amount £3,000; s. 1H(2)-(3), 1I 18 per cent within the unused basic rate band, 24 per cent above and on all gains of a higher rate taxpayer, quoted): gains £2,999 / £3,000 / £3,001 / £40,700 / £40,701 with no income; £13,000 with employment £60,000
#guard (UkTax26.personCalc UkTax26.p2025 {} { gains := 2999 } {}).cgt == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { gains := 3000 } {}).cgt == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { gains := 3001 } {}).cgt == 180000
#guard (UkTax26.personCalc UkTax26.p2025 {} { gains := 40700 } {}).cgt == 6786000000
#guard (UkTax26.personCalc UkTax26.p2025 {} { gains := 40701 } {}).cgt == 6786240000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 60000, gains := 13000 } {}).cgt == 2400000000
-- provenance: statute (SSCBA 1992 s. 8(1)-(2): primary Class 1 at 8 per cent between the primary threshold £12,570 and the upper earnings limit £50,270, 2 per cent above (annual earnings period); none from pensionable age 66, quoted): employment £12,570 / £12,571 / £50,270 / £50,271; £50,270 at 66
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 12570 } {}).class1 == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 12571 } {}).class1 == 80000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 50270 } {}).class1 == 3016000000
#guard (UkTax26.personCalc UkTax26.p2025 {} { employment := 50271 } {}).class1 == 3016020000
#guard (UkTax26.personCalc UkTax26.p2025 {} { age := 66, employment := 50270 } {}).class1 == 0
-- provenance: statute (SSCBA 1992 s. 15(3ZA): Class 4 at 6 per cent between £12,570 and £50,270, 2 per cent above, quoted): profits £12,570 / £12,571 / £50,270 / £50,271
#guard (UkTax26.personCalc UkTax26.p2025 {} { trading := 12570 } {}).class4 == 0
#guard (UkTax26.personCalc UkTax26.p2025 {} { trading := 12571 } {}).class4 == 60000
#guard (UkTax26.personCalc UkTax26.p2025 {} { trading := 50270 } {}).class4 == 2262000000
#guard (UkTax26.personCalc UkTax26.p2025 {} { trading := 50271 } {}).class4 == 2262020000
-- provenance: statute (ITA 2007 ss. 45-46, 2025-26: married couple's allowance £11,270, "reduced by half the excess" of adjusted net income over £37,700, not below the minimum £4,360; relief at 10 per cent, quoted): income £37,700 / £37,702 / £51,518 / £51,520 / £200,000
#guard UkTax26.mcaReduction UkTax26.p2025 (UkTax26.gbp 37700) == 1127000000
#guard UkTax26.mcaReduction UkTax26.p2025 (UkTax26.gbp 37702) == 1126900000
#guard UkTax26.mcaReduction UkTax26.p2025 (UkTax26.gbp 51518) == 436100000
#guard UkTax26.mcaReduction UkTax26.p2025 (UkTax26.gbp 51520) == 436000000
#guard UkTax26.mcaReduction UkTax26.p2025 (UkTax26.gbp 200000) == 436000000
-- B2 statute tests: end
