import AuTax.Person

/-!
# The household: family tax benefit, the Medicare levy's family reduction and surcharge

Australia assesses individuals; the family enters through the Medicare levy (family income threshold, MLA s. 8),
the surcharge's family thresholds (ss. 8C, 8D) and family tax benefit (FA Act 1999 Sch 1, on the family's adjusted
taxable income, Sch 3 cl 3). Children's ages decide FTB categories: under 13 / 13 and over for Part A (cl 7);
youngest under 5 / 5 and over for Part B (cl 30); a couple gets no Part B once the youngest has turned 13 (cl 28D).
Children aged 16-19 are taken to be full-time secondary students (FTB children; `unsupported` note); 20 and over
are not FTB children.
-/

namespace AuTax

structure Household where
  id : String
  year : Nat := 2025
  persons : List Person
  /-- MLA s. 8(1)(a): married-person status is treated as status on the last day of the income year. -/
  married : Bool := false
  children : List Nat := []
  /-- Grandfathered energy supplement (FA Act Sch 1 cll 6A, 25C, 29AA: only for recipients before 20 Sept 2016).
  Off by default (a new claimant); the OECD includes it. -/
  energySupplement : Bool := false
  /-- Claim Parenting Payment (Single) where entitled (Social Security Act 1991; annualised as in the OECD
  country chapter). Off by default: the contract's `benefits` are universal child benefits; the OECD includes it. -/
  incomeSupport : Bool := false
  /-- The two adults live together as a couple without being married (input `"cohabiting": true`, kernel API
  1.0.2; `"deFacto": true` is read the same). -/
  cohabiting : Bool := false
  deriving Repr, Inhabited

def sumBy {α : Type} (l : List α) (f : α → Int) : Int := l.foldl (fun a x => a + f x) 0

def ftbChildren (h : Household) : List Nat := h.children.filter (· ≤ 19)

/-- Dependent children for the levy (ITAA 1997 s. 961-5(1)(c): a child under 21, or a student under 25; here
under 21). -/
def levyChildren (h : Household) : Int := (h.children.filter (· < 21)).length

/-- Members of a couple: married, or cohabiting as a couple. Australian law treats a de facto partner exactly as a
spouse: ITAA 1997 s. 995-1 "spouse" includes "another individual (whether of the same sex or a different sex) who
... although not legally married to the individual, lives with the individual on a genuine domestic basis in a
relationship as a couple" (applied to the Medicare levy and surcharge through MLA s. 3(4) and ITAA 1936 s. 6(1)
"spouse"), and the family assistance law's "member of a couple" (FA Act s. 3(1), adopting Social Security Act 1991
s. 4) covers a de facto relationship. Two adults who are neither are two unrelated adults; the children belong to
the first. -/
def coupled (h : Household) : Bool := h.persons.length = 2 && (h.married || h.cohabiting)

/-! ## Family tax benefit -/

structure Ftb where
  partA : Int
  partB : Int
  ati : Int
  method : String
  deriving Repr

/-! ## Parenting Payment (Single): the income-support passport

Parameters for 2024-25 as annualised in OECD, Taxing Wages 2026, country chapter "Australia (2024-2025 income tax
year)", Other transfers: maximum PP(S) AUD 26,104.20; reduced by AUD 0.40 per AUD 1 of income above AUD 5,735.60
plus AUD 639.60 for each child other than the first; Pharmaceutical Allowance AUD 176.80 "added to the maximum
basic rate ... Anyone with a PP(S) entitlement, after PA has been added, receives the full amount of PA";
Energy Supplement AUD 312; Telephone Allowance AUD 146.71; sole parents with a child under 14. (Parameters, not
the statute: the Social Security Act 1991 rate calculator is fortnightly; these are the OECD's annual sums.) -/

structure Pps where
  payment : Int
  telephone : Int
  deriving Repr

def ppsCalc (p : Params) (h : Household) (income : Int) : Pps :=
  let kids := h.children.filter (· < 14)
  if !h.incomeSupport || coupled h || kids.isEmpty || p.label ≠ "2024-25" then { payment := 0, telephone := 0 } else
  let free := 573560 + 63960 * ((kids.length : Int) - 1)
  let mx := 2610420 + 17680 + (if h.energySupplement then 31200 else 0)
  let rate := mx - pct (pos (income - free)) 4000
  if rate ≤ 0 then { payment := 0, telephone := 0 }
  else { payment := max rate 17680, telephone := 14671 }

def ftbCalc (p : Params) (h : Household) (atis : List Int) (onIncomeSupport : Bool := false) : Ftb :=
  let kids := ftbChildren h
  let n : Int := kids.length
  if kids.isEmpty then { partA := 0, partB := 0, ati := 0, method := "no FTB child" } else
  -- Sch 3 cl 3: a member of a couple's ATI includes the partner's.
  let fam := if coupled h then sumBy atis id else (atis.headD 0)
  let es := h.energySupplement
  let supp := if fam > aud p.ftbASuppLimit then 0 else n * p.ftbASuppC
  let stdA := sumBy kids fun a => if a < 13 then p.ftbAUnder13C else p.ftbA13plusC
  let esMax := if es then sumBy kids fun a => if a < 13 then p.esAUnder13C else p.esA13plusC else 0
  let maxRate := stdA + supp + esMax
  let base := n * p.ftbABaseC + supp + (if es then n * p.esABaseC else 0)
  -- cl 3 step 2 / cl 38M: 20 % of ATI above the lower income free area (cl 38N).
  -- cl 38L: a recipient of a social security pension or benefit has a nil income excess.
  -- Method 1 is a kernel `Taper`: the maximum rate withdrawn at 20 % above the lower income free area, never
  -- below the base rate (cl 3 step 4). Method 2: the base rate withdrawn at 30 % above the higher income free area.
  let m1T : TaxKernel.Taper := { full := maxRate, start := aud p.ftbALIFA, num := p.ftbATaper1, den := 10000,
                                 floor := base }
  let m1raw : TaxKernel.Taper := { m1T with floor := -1000000000 }
  let m2T : TaxKernel.Taper := { full := base, start := aud p.ftbAHIFA, num := p.ftbATaper2, den := 10000 }
  let fam' := if onIncomeSupport then 0 else fam
  let (a, meth) :=
    if fam ≤ aud p.ftbAHIFA || onIncomeSupport then (m1T.amount fam', "Method 1 (cl 3)")   -- cl 1(2)(a)
    else (pos (max (m2T.amount fam) (m1raw.amount fam)), "Method 2 (cl 25)")             -- cl 25 steps 2-4
  -- Part B (cl 29): youngest FTB child; 16-18 counted (senior secondary); couple with youngest 13+ nil (cl 28D).
  let kidsB := kids.filter (· ≤ 18)
  let youngest := kidsB.foldl min 99
  let b :=
    if kidsB.isEmpty then 0
    else if coupled h && youngest ≥ 13 then 0
    else
      let primary := if coupled h then atis.foldl max 0 else atis.headD 0
      if primary > aud p.ftbBPrimaryLimit && !onIncomeSupport then 0   -- cl 28B(1) (indexed), (2)
      else
        let mx := (if youngest < 5 then p.ftbBUnder5C else p.ftbB5plusC) + p.ftbBSuppC +
          (if es then (if youngest < 5 then p.esBUnder5C else p.esB5plusC) else 0)
        if coupled h then
          let lower := atis.foldl min (atis.headD 0)
          -- cl 29(2), cll 32-33: a kernel `Taper` on the lower earner's ATI
          ({ full := mx, start := aud p.ftbBFreeArea, num := p.ftbBTaper, den := 10000 } : TaxKernel.Taper).amount lower
        else mx
  { partA := a, partB := b, ati := fam, method := meth }

/-! ## Medicare levy (s. 8 family reduction) and surcharge (ss. 8B-8D) -/

/-- MLA s.8(7): "each reference to $45,907 ... $59,886" (FY2024-25),
"each reference to $47,238 ... $61,623" (FY2025-26), for the relevant person entitled under s.160AAAA.
The spouse retains that spouse's own threshold. Sections8(3)-(4) share reductions on pre-s.8 levies
and transfer only excess reductions; s.8(1) exemption itself creates no transferable excess. -/
def seniorFamilyLevies (p : Params) (h : Household) (tis base : List Int) (ftbPayable : Bool) : List Int :=
  let kids := levyChildren h
  if !coupled h && kids = 0 then base else
  let fi := if coupled h then sumBy tis id else tis.headD 0
  let count := if coupled h || ftbPayable then kids else 0
  let fit := fun x : Person => aud ((if x.seniorRebateEntitled then p.mlSeniorFamily else p.mlFamily) +
    p.mlFamilyChild * count)
  let reduction := fun (x : Person) (ti levy other : Int) =>
    let f := fit x
    if fi ≤ f then levy else
      let red := pos (f * p.mlRate - (fi - f) * p.mlFamilyTaper)
      ticksToCents (if coupled h && other > 0 then red * ti / fi else red)
  if coupled h then
    match h.persons, tis, base with
    | [x1, x2], [t1, t2], [l1, l2] =>
      let r1 := reduction x1 t1 l1 l2
      let r2 := reduction x2 t2 l2 l1
      [pos (l1 - r1 - pos (r2 - l2)), pos (l2 - r2 - pos (r1 - l1))]
    | _, _, _ => base
  else
    match h.persons, tis, base with
    | x :: _, ti :: _, l :: rest => pos (l - reduction x ti l 0) :: rest
    | _, _, _ => base

/-- The levy of every person after MLA ss. 7 and 8 (in cents), given taxable incomes `tis` and whether FTB is
payable (s. 8(6): a single person's threshold rises for a child only if FTB was payable for that child). -/
def familyLevies (p : Params) (h : Household) (tis : List Int) (ftbPayable : Bool) : List Int :=
  let base := (h.persons.zip tis).map fun (x, ti) => levyPersonC p x ti
  if p.mlSeniorFamily > 0 && h.persons.any (·.seniorRebateEntitled) then
    seniorFamilyLevies p h tis base ftbPayable else
  let kids := levyChildren h
  let family := coupled h || (kids > 0)
  if !family then base else
  let fi := if coupled h then sumBy tis id else tis.headD 0
  let kidsCounted := if coupled h || ftbPayable then kids else 0
  let fit := aud (p.mlFamily + p.mlFamilyChild * kidsCounted)
  -- s. 8(1): the family exemption is the family's: both spouses, or, for a parent who is not coupled, the parent alone
  -- (an unrelated second adult keeps the s. 7 levy; round 12 fix: it used to be zeroed too)
  if fi ≤ fit then (if coupled h then tis.map fun _ => 0 else 0 :: base.drop 1)
  else
    -- s. 8(2): reduce by 2 % of the threshold less 8 % of the excess (in ticks, cents x bp)
    let red := pos (fit * p.mlRate - (fi - fit) * p.mlFamilyTaper)
    if red = 0 then base else
    if coupled h then
      match tis, base with
      | [t1, t2], [l1, l2] =>
        if l1 > 0 && l2 > 0 then
          -- s. 8(3): each spouse's reduction is the share of family income that is not the spouse's
          let r1 := ticksToCents (red * t1 / fi)
          let r2 := ticksToCents (red * t2 / fi)
          -- s. 8(4): an excess over one's own levy reduces the spouse's levy
          let e1 := pos (r1 - l1)
          let e2 := pos (r2 - l2)
          [pos (l1 - r1 - e2), pos (l2 - r2 - e1)]
        else if l1 > 0 then [pos (l1 - ticksToCents red), l2]
        else if l2 > 0 then [l1, pos (l2 - ticksToCents red)]
        else base
      | _, _ => base
    else
      match base with
      | l1 :: rest => pos (l1 - ticksToCents red) :: rest
      | [] => base

/-- Surcharge rate (bp) for income `isp` against tier thresholds `t1 < t2 < t3` (MLA ss. 8B(2)-(4); PHI Act
s. 22-30: a tier 2 earner's income exceeds the tier 2 threshold, ...). -/
def mlsRate (p : Params) (isp t1 t2 t3 : Int) : Int :=
  if isp > aud t3 then p.mlsRate3 else if isp > aud t2 then p.mlsRate2 else if isp > aud t1 then p.mlsRate1 else 0

/-- The tier-1 surcharge on its own is a kernel `Surcharge` with an exemption limit and no glide zone (charged on
the whole income once it exceeds the threshold): the kernel's `exempt_notch` applies (`Theorems`). -/
def mlsTier1 (p : Params) : TaxKernel.Surcharge := { rate := p.mlsRate1, exempt := p.mlsT1 }

/-- MLS of each person (cents): 8B single without dependants, 8C single with dependants (family thresholds),
8D married (combined income against family thresholds; own income above the s. 8D(3)(c) floor). Charged on
taxable income (no reportable fringe benefits here). -/
def surcharges (p : Params) (h : Household) (tis isps : List Int) : List Int :=
  let kids := levyChildren h
  let step := p.mlsChildStep * pos (kids - 1)
  let fam (t : Int) := 2 * t + step
  if coupled h then
    let comb := sumBy isps id
    let r := mlsRate p comb (fam p.mlsT1) (fam p.mlsT2) (fam p.mlsT3)
    let anyUncovered := h.persons.any fun x => !x.privateCover && !(x.medicarePrescribedPerson && (h.year = 2025 || h.year = 2026))
    (h.persons.zip (tis.zip isps)).map fun (x, t, i) =>
      if anyUncovered && !(x.medicarePrescribedPerson && (h.year = 2025 || h.year = 2026)) && i > aud p.mlsMarriedFloor then pct t r else 0
  else
    ((List.range h.persons.length).zip (h.persons.zip (tis.zip isps))).map fun (k, x, t, i) =>
      if x.privateCover || (x.medicarePrescribedPerson && (h.year = 2025 || h.year = 2026)) then 0
      else if k = 0 && kids > 0 then pct t (mlsRate p i (fam p.mlsT1) (fam p.mlsT2) (fam p.mlsT3))
      else pct t (mlsRate p i p.mlsT1 p.mlsT2 p.mlsT3)

/-- A New Tax System (Medicare Levy Surcharge—Fringe Benefits) Act1999 ss.12-15,
FY2024-25 and FY2025-26: "1% of that total", plus "0.25"/"0.5 of a percentage point" for tiers2/3.
`reportableFringeBenefitsTotal` is the already reported annual grossed-up statutory total, not net benefits.
Annual indexed tier thresholds: ATO publication updated12June2025, both income-year tables.
Section15(1)(c): "income ... exceeds $27,222" (2025), "$28,011" (2026), separately from the family tier.
Full-year status/cover; prescribed person declaration excludes s.251VA treatment as non-prescribed. -/
def fringeSurcharges (p : Params) (h : Household) (isps : List Int) : List Int :=
  if h.year ≠ 2025 && h.year ≠ 2026 then h.persons.map fun _ => 0 else
  let kids := levyChildren h
  let step := p.mlsChildStep * pos (kids - 1)
  let fam := fun t : Int => 2 * t + step
  if coupled h then
    let r := mlsRate p (sumBy isps id) (fam p.mlsT1) (fam p.mlsT2) (fam p.mlsT3)
    let uncovered := h.persons.any fun x => !x.privateCover && !x.medicarePrescribedPerson
    (h.persons.zip isps).map fun (x, i) =>
      if uncovered && !x.medicarePrescribedPerson && i > aud p.mlsMarriedFloor then
        pct (reportableFringeC x) r else 0
  else
    ((List.range h.persons.length).zip (h.persons.zip isps)).map fun (k, x, i) =>
      if x.privateCover || x.medicarePrescribedPerson then 0 else
      let r := if k = 0 && kids > 0 then mlsRate p i (fam p.mlsT1) (fam p.mlsT2) (fam p.mlsT3)
        else mlsRate p i p.mlsT1 p.mlsT2 p.mlsT3
      pct (reportableFringeC x) r

/-! ## Everything -/

structure PersonResult where
  taxable : Int
  frankingCredit : Int
  basicTax : Int
  lito : Int
  seniorOffset : Int
  smallBusinessOffset : Int
  incomeTax : Int
  levy : Int
  surcharge : Int
  div293 : Int
  contribTax : Int
  help : Int
  repaymentIncome : Int
  broadIncome : Int
  deriving Repr

/-- 2015 Regulation s.12(1),(3): both spouses entitled, donor base exceeds tax
"disregarding any credits or rebates", recipient rebate below its base. Donor base decreases
by that excess. Under s.12(3)(b)(ii),(4), for ordinary resident taxable income above "$6 000",
recipient increment is max(base - (income-6000)*"0.15",0), not the donor's whole unused amount.
Section12(5) listed exempt government pensions are outside the ordinary-assessable-pension contract.
Full-year ordinary spouses; entitlement under s.10 is declared before the base adjustment. -/
def seniorOffsetsC (p : Params) (h : Household) : List Int :=
  if coupled h then
    match h.persons with
    | [x1, x2] =>
      -- 2015Reg s.9(2)item2: spouse "base rebate amount ... $1 602", FY2024-25/FY2025-26.
      let base := aud 1602
      let excess := fun (donor recipient : Person) =>
        if donor.seniorRebateEntitled && recipient.seniorRebateEntitled && saptoC p recipient true < base then
          pos (base - basicTaxC p (taxableIncomeC p donor)) else 0
      let received := fun (donor : Person) (ex : Int) =>
        if ex = 0 then 0 else
        let ti := taxableIncomeC p donor
        if ti > aud 6000 then pos (base - pct (ti - aud 6000) 1500) else ex
      let e1 := excess x1 x2
      let e2 := excess x2 x1
      [saptoAmountC p x1 (base - e1 + received x2 e2),
       saptoAmountC p x2 (base - e2 + received x1 e1)]
    | _ => h.persons.map fun x => saptoC p x true
  else h.persons.map fun x => saptoC p x false

structure Result where
  persons : List PersonResult
  ftb : Ftb
  incomeTax : Int
  medicareLevy : Int
  mls : Int
  div293 : Int
  contribTax : Int
  help : Int
  benefits : Int
  pps : Pps
  deriving Repr

def compute (h : Household) : Result :=
  let p := paramsFor h.year
  let tis := h.persons.map (taxableIncomeC p)
  let broad := h.persons.map (broadIncomeC p)
  -- PP(S) income test on the parent's ordinary income (here: assessable income before deductions, in cents)
  let pps := ppsCalc p h (assessableC p (h.persons.headD default))
  -- FA Act1999 Sch3 cl2(1)(b): "the individual's adjusted fringe benefits total for that year";
  -- FY2024-25 and FY2025-26, statutory adjusted total declared separately from reported total.
  let ftbIncome := if h.year = 2025 || h.year = 2026 then
    -- Sch3 cl2(1)(c): "target foreign income"; concluding words:
    -- "less ... deductible child maintenance expenditure"; definitions cl5/cl8 supplied as declarations.
    (h.persons.zip broad).map fun (x, b) => b + aud (pos x.adjustedFringeBenefitsTotal +
      pos x.targetForeignIncome - pos x.deductibleChildMaintenance) else broad
  let ftb := ftbCalc p h ftbIncome (pps.payment > 0)
  let ordinaryLevies := familyLevies p h tis (ftb.partA + ftb.partB > 0)
  -- ITAA1936 s.251T(a): ordinary levy "is not payable" by a whole-year prescribed person;
  -- apply after the pre-s.9 family calculation so the spouse reduction keeps its statutory allocation.
  let levies := (h.persons.zip ordinaryLevies).map fun (x, l) => if x.medicarePrescribedPerson && (h.year = 2025 || h.year = 2026) then 0 else l
  -- ITAA1997 s.995-1/ATO: income for MLS purposes includes reportable fringe benefits.
  let isps := if h.year = 2025 || h.year = 2026 then
    (h.persons.zip broad).map fun (x, b) => b + reportableFringeC x else broad
  let mls := (surcharges p h tis isps).zipWith (· + ·) (fringeSurcharges p h isps)
  let senior := seniorOffsetsC p h
  let rs := (h.persons.zip (tis.zip (levies.zip (mls.zip (broad.zip senior))))).map fun (x, ti, lv, ms, bi, so) =>
    -- HESA s.154-5(1)(c): "the reportable fringe benefits total for the income year"
    -- enters repayment income in both FY2024-25 and FY2025-26; native total is already reported.
    -- HESA2003s.154-5(1)(d): "the person's exempt foreign income"; s.154-5(4)-(5) qualified net declaration.
    let ri := bi + (if h.year = 2025 || h.year = 2026 then
      reportableFringeC x + aud (pos x.exemptForeignIncome) else 0)
    let ati := bi + (if h.year = 2025 || h.year = 2026 then
      aud (pos x.adjustedFringeBenefitsTotal + pos x.targetForeignIncome - pos x.deductibleChildMaintenance) else 0)
    let bt := personBasicTaxC p x ti -- ITRA1986s13/Sch11PartI; qualifiedminor2025/2026.
    -- ITAA1997s61-110(1)(a): no LITO without residence at any time in the year.
    -- Yearkeys2025/2026 parse the status; earlier keys retain their existing input route.
    -- ITAA1997s61-115(2): LITO excludes liability attributable to eligible income;
    -- s61-115(3) rebate case is outside the declared ordinary-minor assessment.
    let lo := if x.residentDuringIncomeYear then
      min (litoC p ti + lmitoC p ti) (basicTaxC p (ti - minorEligibleIncomeC x ti)) else 0
    let fc := personFrankingCreditC x -- ITAA1997 s.207-20(2): same declared credit as gross-up.
    -- ITAA 1997 s. 63-10: LITO (non-refundable) first; franking offset refundable (s. 67-25), applied last.
    -- ITAA1997 ss.63-10,67-25: non-refundable senior rebate before refundable franking offset.
    -- ITAA1997s.328-360, s.63-10: declared eligible small-business offset is non-refundable.
    let sb := if h.year = 2025 || h.year = 2026 then smallBusinessOffsetC x ti bt else 0
    let it := pos (bt - lo - so - sb) - fc
    { taxable := ti, frankingCredit := fc, basicTax := bt, lito := min lo bt,
      seniorOffset := min so (pos (bt - lo)), smallBusinessOffset := min sb (pos (bt - lo - so)), incomeTax := it, levy := lv,
      surcharge := ms, div293 := div293C p x, contribTax := contribTaxC p x,
      help := if x.helpDebt then helpRepaymentC p ri else 0, repaymentIncome := ri, broadIncome := ati : PersonResult }
  -- 2026-11-30: HESA s. 154-1 (2) (compilation of 29.4.2026): "A person is not liable under this section to pay an
  -- amount for an income year if, under section 8 of the Medicare Levy Act 1986: (a) no Medicare levy is payable by the
  -- person on the person's taxable income for the income year; or (b) the amount of the Medicare levy payable by the
  -- person on the person's taxable income for the income year is reduced." A person whose s. 8 levy is below the s. 7
  -- levy repays no HELP; from income year 2025-26 (key 2026).
  let s8 := (h.persons.zip (tis.zip ordinaryLevies)).map fun (x, ti, l) =>
    decide (h.year ≥ 2026) && decide (l < levyPersonC p x ti)
  let rs := (rs.zip s8).map fun (r, off) => if off then { r with help := 0 } else r
  { persons := rs, ftb := ftb,
    incomeTax := sumBy rs (·.incomeTax), medicareLevy := sumBy rs (·.levy), mls := sumBy rs (·.surcharge),
    div293 := sumBy rs (·.div293), contribTax := sumBy rs (·.contribTax), help := sumBy rs (·.help),
    benefits := ftb.partA + ftb.partB + pps.payment + pps.telephone, pps := pps }

/-- The household's burden used by the searches: income tax (after refundable offsets) + Medicare levy + MLS +
Division 293 + the fund's contributions tax + HELP repayment (if any) - FTB. -/
def burden (r : Result) : Int := r.incomeTax + r.medicareLevy + r.mls + r.div293 + r.contribTax + r.help - r.benefits

end AuTax
