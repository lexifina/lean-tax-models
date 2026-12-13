import JpGlobal.Y2026.Pit.Person
import JpGlobal.Y2026.Pit.Benefit

-- Copied from the vendored 1.x `JpTax/Household.lean` by y2026/tools/pit_copy.py (namespace JpTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# From the canonical household to persons, and back

Japan taxes individuals: each adult has its own income tax and 住民税, and a married couple's spouse deductions depend on
the other spouse's 合計所得金額. Choices made here (each a statutory default or a stated assumption):

* **Dependants.** All children are claimed by the adult with the larger 総所得金額等 (所得税法施行令第219条第2項第2号: when
  the declarations do not settle it, "総所得金額、退職所得金額及び山林所得金額の合計額...が最も大きい居住者の扶養親族"); ties go
  to the first adult. Children have no income unless the (Japan-only) field `wages` is given.
* **Spouse.** In a married couple the spouse with the larger 合計所得金額 claims the other (配偶者控除 or 配偶者特別控除;
  第83条の2第2項第1号 forbids both claiming each other).
* **ひとり親.** One unmarried adult with a child is a ひとり親 (第2条第1項第31号; no de facto spouse assumed); two unmarried
  adults with children are taken to be a de facto couple, so neither is. For the 住民税 調整控除 (whose amount depends on
  the parent's sex) the single parent is taken to be the mother unless `jpSingleParentSex` is "M".
* **Investment income** (household totals, split equally between the adults when it matters, the odd yen to the first):
  interest on deposits is 源泉分離課税 (措置法第3条: 15 % + 復興 0.315 %; 地方税法第71条の6 利子割 5 %); listed-share
  dividends default to 確定申告不要 (措置法第8条の5: withheld at 15.315 % + 配当割 5 %, final, outside the 合計所得金額);
  `jpDividends: "aggregate"` taxes them with the other income instead (総合課税, with 配当控除); capital gains on listed
  shares are taken to be in a 特定口座 with withholding (措置法第37条の11, 第37条の11の5: 15.315 % + 株式等譲渡所得割 5 %,
  final). No NISA.
* **Rental income** (net) is attributed to the stated recipient; only unassigned household rent is split equally as an estimate. **Charitable** gifts are made by the adult with the larger
  総所得金額等 and are 特定寄附金 (第78条; e.g. to a 公益社団法人 or 認定NPO法人) not designated by the ward's ordinance, so
  they give no 住民税 credit.
* **pensionContributions** are iDeCo contributions (小規模企業共済等掛金控除, 第75条), given to the first adult up to its
  limit (確定拠出年金法施行令第36条: 23,000 yen a month for an employee without a company plan or a dependent spouse,
  68,000 for others), then to the second; anything above is ignored and reported.
-/

namespace JpTax26

structure Adult where
  /-- age on 31 December of the tax year (所得税法第85条; L012, reviewer D4 2026-12-12: see `PersonIn.age`) -/
  age : Int
  wages : Int
  selfEmployment : Int
  pension : Int
  rentalIncome : Int := 0  -- 所得税法12・22(2)・26(2): this adult's separately reported net rent.
  /-- Final employment-insurance business class; independent of health membership. -/
  employmentBusinessClass : String := ""
  /-- Final ordinary employment-insurance membership throughout the calendar year.
      insured/excluded; all wages are ordinary employment wages under the existing
      twelve-instalment payment convention. Eligibility is not inferred from wages. -/
  employmentInsuranceStatus : EmpInsStatus := .unstated
  /-- Short-time tests (coverMonths): weekly hours (default 40, full time), insured staff of the employer (default 51,
      a 特定適用事業所) and student status (default false). -/
  weeklyHours : Int := 40
  employerInsuredStaff : Int := 51
  student : Bool := false
  deriving Repr, Inhabited

/-- L057 (reviewer D5 2026-12-12): who claims the spouse and the children (`jpSpouseClaimant`), was a String compared with
"higher" / "lower"; `best` (the default) and any other text compute the cheapest election, as before. -/
inductive SpouseClaimant where
  | best | higher | lower | other (text : String)
  deriving Repr, BEq, Inhabited
def SpouseClaimant.ofString : String → SpouseClaimant
  | "best" => .best | "higher" => .higher | "lower" => .lower | s => .other s

structure Child where
  age : Int
  wages : Int := 0
  deriving Repr, Inhabited

structure Household where
  id : String
  year : Int
  adults : List Adult
  married : Bool
  children : List Child
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  aggregateDividends : Bool := false
  declaredDividends : Bool := false   -- 申告分離課税 (措置法第8条の4) instead of 確定申告不要
  declaredGains : Bool := false       -- gains declared under 措置法第37条の11 instead of the 特定口座 withholding
  singleParentMother : Bool := true
  taxSpouseEquivalent : Bool := false
  /-- `jpSpouseClaimant`: "best" (default), "higher" or "lower" (see `compute`); L057 (reviewer D5): a `SpouseClaimant`,
  any other text reads as `best`, as before -/
  spouseClaimant : SpouseClaimant := .best
  /-- Final resident-tax attribution of each under-16 dependant, in child order (地方税法23条4項・292条4項). -/
  residentTaxClaimants : List (Option Nat) := []
  /-- `jptax --oecd` (convention mode, never the default): the OECD's flat social-insurance rates (`socialOecd`) and its
  第28条第3項 formula for the 給与所得 at every wage. -/
  oecd : Bool := false
  healthPrefecture : HealthPrefecture := .unstated
  fullTimeOfficer : Bool := false
  ordinaryEmployeeEstimate : Bool := true
  /-- Actual deductible pension payments supplied through the explicit Global profile. -/
  socialPaid : List Int := []
  retirementForBasic : Int := 0
  deriving Repr, Inhabited

structure Result where
  persons : List (PersonIn × PersonOut × SocialOut)
  incomeTax : Int          -- declared national tax net of its reported surtax, plus separate income tax
  fukkoTotal : Int         -- 復興特別所得税
  localTax : Int           -- 住民税 所得割 + 均等割 + 森林環境税 + 利子割/配当割/株式等譲渡所得割
  employeeSocial : Int
  benefits : Int
  sepNational : Int        -- the 15 % part of the separate taxes
  sepFukko : Int
  sepLocal : Int
  idecoIgnored : Int
  fuyoTeate : Int := 0     -- 児童扶養手当 (in `benefits`)
  unsupported : List String
  deriving Repr

def childRelative (c : Child) : Relative := { age := c.age, income := kyuyoShotoku c.wages }

/-- The child as a relative in tax year `y` (令和6年分: 給与所得 by that year's 別表第五, the 48 万 limit). -/
def childRelativeY (y : Int) (c : Child) : Relative :=
  { age := c.age, income := kyuyoShotokuY y c.wages, lim := douitsuLimitY y }

/-- Split `x` into `k` near-equal parts, the remainder to the first. -/
def splitAmount (x : Int) (k : Nat) : List Int :=
  if k = 0 then [] else
  let q := x / k
  (List.range k).map fun i => if i = 0 then x - q * ((k : Int) - 1) else q

def insuredAdult (h : Household) (a : Adult) : Bool :=
  if h.year == 2026 && h.fullTimeOfficer then decide (a.wages > 0) else insuredEmployee a.wages

/-- model review, 2 Dec 2026 (BL-JP-02): the 23,000 yen a month limit is that of a 第2号被保険者 (確定拠出年金法 第62条第1項第2号,
第69条; 同施行令 第36条), a person insured under the 厚生年金: `covered` is false for a wage earner whom 厚生年金保険法 第12条
leaves out (under 20 hours a week, a small employer, a student: `coverMonths`), who is a 第1号被保険者 with the 68,000 yen
limit unless a dependent spouse. -/
def idecoCap (a : Adult) (spouseInsured : Bool) (married : Bool) (covered : Bool := true) : Int :=
  if a.age ≥ 65 then 0
  else if insuredEmployee a.wages && covered then 276000
  else if married && spouseInsured && decide (a.wages + a.selfEmployment + a.pension < 1300000) then 276000
  else 816000

/-- 健康保険法第3条第7項 (被扶養者) with the 昭和52年 notice on income: a spouse "主としてその被保険者により生計を維持する
もの" whose yearly income is under 1,300,000 yen (1,800,000 from age 60) is covered by the insured spouse at no cost, and
is a 第3号被保険者 for the pension (国民年金法第7条第1項第3号). -/
def dependantCovered (h : Household) (i : Nat) : Bool :=
  let a := h.adults.getD i default
  let o := h.adults.getD (1 - i) default
  h.married && decide (h.adults.length = 2) && insuredAdult h o && !insuredAdult h a &&
    decide (a.wages + a.selfEmployment + a.pension < (if a.age ≥ 60 then 1800000 else 1300000))

def argmaxIdx (xs : List Int) : Nat :=
  (xs.zipIdx.foldl (fun (best : Option (Int × Nat)) (x, i) =>
    match best with
    | none => some (x, i)
    | some (bx, bi) => if x > bx then some (x, i) else some (bx, bi)) none).map (·.2) |>.getD 0

/-- 児童手当 (2024 rules): the 所得 of the higher earner, 総所得金額 less 80,000 yen (児童手当法施行令第3条). -/
def teateShotoku (outs : List PersonOut) (top : Nat) : Int := pos ((outs.getD top default).sogo - 80000)

/-- 扶養親族等 + 児童 of the claimant: the children and a 同一生計配偶者 (one taking a 配偶者控除). -/
def teateDeps (h : Household) (outs : List PersonOut) (top : Nat) : Int :=
  (if (outs.getD top default).dHaigusha > 0 then 1 else 0) + (h.children.length : Int)

/-- The household with the spouse claim made by the adult with the larger 合計所得金額 (`flip = false`) or by the other
adult (`flip = true`), and the children claimed as 扶養親族 by the larger income (`kidsFlip = false`) or by the other
adult; gifts and the 児童手当 claimant stay with the larger income. -/
def computeClaim (h : Household) (flip : Bool) (kidsFlip : Bool := false) : Result :=
  let n := h.adults.length
  let socials := h.adults.map fun a => if h.oecd then socialOecd a.wages a.age h.year else
    social a.wages a.age h.year h.healthPrefecture h.fullTimeOfficer a.employmentBusinessClass
      a.employmentInsuranceStatus h.ordinaryEmployeeEstimate
      (coverMonths h.year a.wages a.weeklyHours a.employerInsuredStaff a.student) (decide (a.weeklyHours ≥ 20) && !a.student)
  let rentals := splitAmount h.rentalIncome n
  let divs := if h.aggregateDividends then splitAmount h.dividends n else List.replicate n 0
  let declare := !h.aggregateDividends && h.declaredDividends
  let sepDivs := if h.aggregateDividends || declare then List.replicate n 0 else splitAmount h.dividends n
  let declDivs := if declare then splitAmount h.dividends n else List.replicate n 0
  let sepInts := splitAmount h.interest n
  let sepGains := if h.declaredGains then List.replicate n 0 else splitAmount h.capitalGains n
  let declGains := if h.declaredGains then splitAmount h.capitalGains n else List.replicate n 0
  let rels := h.children.map (childRelativeY h.year)
  let declaredMinors := n == 2 && (h.year == 2025 || h.year == 2026) && -- 地方税法23条4項・292条4項: final attribution between eligible taxpayers, not only spouses.
    h.residentTaxClaimants.any Option.isSome
  let childUnder23 := rels.any fun d => decide (d.age < 23) && d.fuyo
  let base : List PersonIn := (List.range n).map fun i =>
    let a := h.adults.getD i default
    { age := a.age, wages := a.wages, business := a.selfEmployment, pension := a.pension,
      retirementForBasic := if n == 1 then h.retirementForBasic else 0,
      rental := a.rentalIncome + rentals.getD i 0, dividends := divs.getD i 0, ideco := 0, donations := 0,
      socialIns := (socials.getD i default).total + pos (h.socialPaid.getD i 0), childUnder23, singleParent := false,
      singleParentMother := h.singleParentMother, spouse := none, dependants := [],
      sepInterest := sepInts.getD i 0, sepDividends := sepDivs.getD i 0, sepGains := sepGains.getD i 0,
      declDividends := declDivs.getD i 0, declGains := declGains.getD i 0, oecdKyuyo := h.oecd, year := h.year }
  let incomes := base.map fun p => gokei p (incomeParts p).2.2.2
  let top := argmaxIdx incomes
  -- iDeCo
  let insured := h.adults.map fun a => insuredEmployee a.wages &&
    ((h.year == 2026 && h.fullTimeOfficer) || coverMonths h.year a.wages a.weeklyHours a.employerInsuredStaff a.student > 0)
  let caps := (List.range n).map fun i =>
    idecoCap (h.adults.getD i default) (insured.getD (1 - i) false) h.married (insured.getD i true)
  let (idecos, left) := caps.foldl (fun (acc : List Int × Int) c =>
    let take := min c (pos acc.2); (acc.1 ++ [take], acc.2 - take)) ([], pos h.pensionContributions)
  let single := n = 1 && !h.married && rels.any (·.fuyo)
  -- The welfare assessment proxy has not been re-read for this tax-law patch.
  -- Retain its prior relative comparator separately from annual2026 tax criteria.
  let benefitRels := if h.year = 2026 then rels.map (fun d => { d with lim := douitsuLimit }) else rels
  let benefitSingle := n = 1 && !h.married && benefitRels.any (·.fuyo)
  let persons : List PersonIn := (List.range n).map fun i =>
    let p := base.getD i default
    let other := 1 - i
    let claimant := if flip then 1 - top else top
    let holder := if kidsFlip then 1 - top else top
    let spouse : Option Relative :=
      if h.married && n = 2 && i = claimant then
        some { age := (h.adults.getD other default).age, income := incomes.getD other 0, lim := douitsuLimitY h.year }
      else none
    { p with ideco := idecos.getD i 0,
             donations := if i = top then pos h.charitable else 0,
             singleParent := single && !h.taxSpouseEquivalent, -- 所得税法2(1)(31)ハ; 地方税法23(1)(12)ハ・292(1)(12)ハ.
             spouse,
             dependants := if i = holder then rels else [],
             localMinorCount := if !declaredMinors then none else some ((rels.zipIdx.filter fun (relative, index) =>
               let recipient := ((h.residentTaxClaimants.getD index none).filter (· < n)).getD holder
               relative.fuyo && decide (relative.age < 16) && recipient == i).length) }
  let outs := persons.map person
  let triples := (List.range n).map fun i => (persons.getD i default, outs.getD i default, socials.getD i default)
  let sumO (f : PersonOut → Int) := outs.foldl (fun acc o => acc + f o) 0
  let sepN := sumO (·.sepNational)
  let sepF := sumO (·.sepFukko)
  let sepLocal := sumO (·.sepLocal)
  -- 児童扶養手当 (Benefit.lean): the single parent; 監護等児童 aged 18 or less; 加算対象扶養親族等 = the 扶養親族 children
  let fuyo : Int :=
    if benefitSingle then
      let o := outs.getD 0 default
      let s := fuyoShotoku o.sogo (pos (o.kyuyo - o.adjust) + o.nenkin) (o.kyuyo + o.nenkin)
      fuyoYearY h.year (h.children.filter (fun c => decide (0 ≤ c.age ∧ c.age ≤ 18))).length s
        ((benefitRels.filter (·.fuyo)).map (·.age))
    else 0
  -- 復興財源確保法24条2項「これらの確定金額の合計額」「百円未満…切り捨てる」: settle each person's declared taxes together.
  -- For the contract split, retain the accrued surtax up to the payable amount; separate withholding is not settled again.
  let settled := !h.oecd && (h.year == 2025 || h.year == 2026)
  let declaredSurtax := sumO (fun person => if settled then min person.fukko person.national else person.fukko)
  let declaredTotal := sumO (fun person => if settled then person.national else person.kijun + person.minTax + person.fukko)
  { persons := triples,
    incomeTax := declaredTotal - declaredSurtax + sepN,
    fukkoTotal := declaredSurtax + sepF,
    localTax := sumO (fun o => if h.oecd then o.loc.oecdTotal else o.loc.total) + sepLocal,
    employeeSocial := socials.foldl (fun acc s => acc + s.total) 0,
    benefits := teateYearY h.year (h.children.map (·.age)) (teateShotoku outs top) (teateDeps h outs top) + fuyo,
    fuyoTeate := fuyo,
    sepNational := sepN, sepFukko := sepF, sepLocal := sepLocal,
    idecoIgnored := left,
    unsupported :=
      -- L057 (reviewer D6 2026-12-12): an input value outside a declared list is reported, not silently matched
      (h.adults.filterMap fun a => match a.employmentInsuranceStatus with
        | .other s => some s!"jpEmploymentInsuranceStatus \"{s}\" is not one of insured / excluded: no declared status matched (the ordinary-worker estimate decides)"
        | _ => none) ++
      (match h.spouseClaimant with
        | .other s => [s!"jpSpouseClaimant \"{s}\" is not one of best / higher / lower: the cheapest election computed"]
        | _ => []) ++
      (if h.ordinaryEmployeeEstimate && !h.oecd && !h.fullTimeOfficer && (h.year == 2025 || h.year == 2026) &&
          h.adults.any (fun a => a.wages > 0 && a.employmentInsuranceStatus != EmpInsStatus.insured && a.employmentInsuranceStatus != EmpInsStatus.excluded)
        then ["Ordinary-worker estimate: employment-insurance membership is assumed where no final status is supplied. Wages alone do not establish membership under Employment Insurance Act arts. 4 and 6."] else []) ++
      (if h.year == 2026 && (h.fullTimeOfficer || h.healthPrefecture == HealthPrefecture.osaka) then
        ["JP2026 employee profile: Osaka means insured establishment prefecture; full-time officer attests ordinarily insured remunerated status without concurrent employee capacity. Twelve constant months, no bonuses or leave exemptions; health/care and support follow R7 Jan-Feb/R8 Mar-Dec, support from April. Payroll deduction rounding note1; actual payment timing remains the accrual convention. Employer components retain their separate existing profile. iDeCo limits for low-paid officers and eligibility changes are not resolved by this contribution profile."] else []) ++
      -- Y2026
      (if h.year = 2026 then ["2026 (令和8年分): 基礎控除 620,000 + 措置法 41の16の2 加算, 給与所得控除 annual minimum740,000 (措置法29の4①②; NTA1410/May2026Q&A; statutory salary-income bands below2.2million), 協会けんぽ 東京 令和8年度 rates, 子ども・子育て支援金 and 雇用保険 5/1000 applied; spouse/dependant and single-parent-child income limits62万 (IncomeTaxAct2/Order11-2; FY2027 LocalTaxAct23/292 and Order7-2-2/46-2-2, on2026income), with special-relative deductions excluding ordinary dependency; shared livelihood, resident status, excluded family workers and outside competing claims remain caller eligibility facts. Welfare assessment timing and eligibility, 児童手当 and 厚生年金 標準報酬 caps remain unrefreshed; the welfare relative comparator retains its prior calculation; computes final annual income after December1 reform, not earlier withholding or interim filing balances"] else []) ++
      (if (List.range n).any (fun i =>
            let a := h.adults.getD i default
            !insuredAdult h a && decide (a.wages + a.selfEmployment > 0) && decide (a.age < 60) &&
            !dependantCovered h i)
        then [if h.socialPaid.any (· > 0) then "Actual supplied national-pension payments enter the social-insurance deduction; other non-employee contributions and payments require further facts" else if (h.year == 2025 || h.year == 2026) && !h.oecd && !h.fullTimeOfficer &&
          h.adults.any (fun a => a.employmentInsuranceStatus == EmpInsStatus.insured && a.wages > 0 && !insuredAdult h a)
          then "Employment-insurance membership is separate from health and pension membership. Reported employment premiums enter the social-insurance deduction; national health and pension contributions require their own membership and payment facts." else "国民年金・国民健康保険 for adults who are not insured employees (not modelled; their 社会保険料控除 is 0)"]
        else []) ++
      (if h.adults.any (fun a => decide (a.age ≥ 65) && decide (a.pension > 0))
        then ["後期高齢者医療 / 国民健康保険 / 介護保険第1号 premiums of pensioners (not modelled)"] else []) ++
      (if left > 0 then ["pensionContributions above the iDeCo limits ignored"] else []) ++
      (if h.year = 2024 then ["令和6年分 (2024): 定額減税 (措置法第41条の3の3) included; 住民税 = 令和7年度; 調整給付 (cash, municipalities) not modelled"]
        else if h.year = 2022 ∨ h.year = 2023 then [s!"{h.year}: 所得税 of that year (no 定額減税), 住民税 of the following fiscal year (令和{h.year - 2017}年度), the old 児童手当 regime, that year's 児童扶養手当, 協会けんぽ 東京 and 雇用保険 rates"]
        else if h.year ≠ 2025 then ["only 令和4年分 to 令和7年分 are modelled; the 2025 law was applied"] else []) }

/-- **Who claims the spouse and the children** (monotonicity fix 2026-11-21, global/monoscan). 所得税法第83条の2第2項
(law/shotokuzeiho_2025-12-31.xml): "前項の規定は、同項に規定する生計を一にする配偶者が、次に掲げる場合に該当するときは、
適用しない。一 当該配偶者が前項に規定する居住者として同項の規定の適用を受けている場合" — only one spouse may claim, and the
statute does not say which: the couple chooses. The children are likewise the 扶養親族 of the parent whose 申告書 lists
them (所得税法施行令第219条第1項; its 第2項第2号, the larger 総所得金額等, applies only when the declarations do not settle
it). Both are elections; convention (DESIGN §6, as `krClaimant: "best"`): the four combinations (spouse claim by
either adult, all children with either adult) are computed and the one with the lowest national + 復興 + local tax is
taken (ties: the earlier default, the larger income claiming everything). Before, the larger 合計所得金額 always claimed
both, so the tax jumped when the incomes crossed. `jpSpouseClaimant` "higher" / "lower" fixes both claims on that
adult. -/
def compute (h : Household) : Result :=
  let total (r : Result) : Int := r.incomeTax + r.fukkoTotal + r.localTax
  let hi := computeClaim h false
  if !(h.married && h.adults.length = 2) || h.spouseClaimant == SpouseClaimant.higher then hi
  else if h.spouseClaimant == SpouseClaimant.lower then computeClaim h true true
  else
    [computeClaim h true false, computeClaim h false true, computeClaim h true true].foldl
      (fun best r => if total r < total best then r else best) hi

/- The scan's households (global/monoscan/evidence.md): business income 962 315 -> 1 061 130 beside a spouse's salary
1 710 911, two children. The claimed spouse deduction moves from one spouse to the other as the incomes cross; with
the election the couple's tax no longer falls (it was 56 212 -> 40 500 with the larger income always claiming). -/
private def scanHh (se : Int) : Household :=
  { id := "m", year := 2025, married := true, children := [{ age := 5 }, { age := 12 }],
    adults := [{ age := 40, wages := 0, selfEmployment := se, pension := 0 },
               { age := 38, wages := 1710911, selfEmployment := 0, pension := 0 }] }
private def tot (r : Result) : Int := r.incomeTax + r.fukkoTotal + r.localTax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tot (compute (scanHh 962315)) ≤ tot (compute (scanHh 1061130))
#guard tot (compute (scanHh 1061130)) ≤ min (tot (computeClaim (scanHh 1061130) false)) (tot (computeClaim (scanHh 1061130) true))

end JpTax26

-- B5 statute tests: begin (yen; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (健康保険法第40条第1項: 第1級 58,000円 (報酬月額 63,000円未満), 第2級 68,000円, 第49級 1,330,000円 (1,295,000円以上1,355,000円未満), 第50級 1,390,000円 (1,355,000円以上), via anchors anchor_JpTax26_kenpoTop, anchor_JpTax26_kenpoGrades): annual wage 12 x 63,000 - 1 / 12 x 63,000 / 12 x 1,355,000 - 1 / 12 x 1,355,000 / 100,000,000
#guard JpTax26.kenpoStd (12 * 63000 - 1) == 58000
#guard JpTax26.kenpoStd (12 * 63000) == 68000
#guard JpTax26.kenpoStd (12 * 1355000 - 1) == 1330000
#guard JpTax26.kenpoStd (12 * 1355000) == 1390000
#guard JpTax26.kenpoStd 100000000 == 1390000
-- provenance: statute (厚生年金保険法第20条第1項 (令和2年政令第246号): 第1級 88,000円 (93,000円未満), 第2級 98,000円, 第31級 620,000円 (605,000円以上635,000円未満), 第32級 650,000円 (635,000円以上), via anchors anchor_JpTax26_kouseiTop, anchor_JpTax26_kouseiGrades): annual wage 12 x 93,000 - 1 / 12 x 93,000 / 12 x 635,000 - 1 / 12 x 635,000 / 100,000,000
#guard JpTax26.kouseiStd (12 * 93000 - 1) == 88000
#guard JpTax26.kouseiStd (12 * 93000) == 98000
#guard JpTax26.kouseiStd (12 * 635000 - 1) == 620000
#guard JpTax26.kouseiStd (12 * 635000) == 650000
#guard JpTax26.kouseiStd 100000000 == 650000
-- provenance: statute (所得税法第35条第4項 公的年金等控除額: 65歳未満 130万円以下 60万円, 130万円超410万円以下 25% + 27万5千円, 410万円超770万円以下 15% + 68万5千円; 65歳以上 330万円以下 110万円; 公的年金等以外の合計所得金額 1,000万円超 2,000万円以下は 10万円少ない額, via anchor anchor_JpTax26_nenkinKojo100_a): 雑所得 of pensions 1,000,000 (under 65 / 65+), 3,000,000 (65+), 4,100,000 and 7,700,000 (under 65), 3,000,000 (65+) with other income 15,000,000
#guard JpTax26.nenkinZatsu 1000000 0 false == 400000
#guard JpTax26.nenkinZatsu 1000000 0 true == 0
#guard JpTax26.nenkinZatsu 3000000 0 true == 1900000
#guard JpTax26.nenkinZatsu 4100000 0 false == 2800000
#guard JpTax26.nenkinZatsu 7700000 0 false == 5860000
#guard JpTax26.nenkinZatsu 3000000 15000000 true == 2000000
-- provenance: statute (所得税法第92条第1項 配当控除: 課税総所得金額 1,000万円以下 配当所得の10%; 超える部分 5%, limited to the tax, via anchor anchor_JpTax26_haitoKojo100): tax 500,000 / 50,000 at 5,000,000 with dividends 1,000,000; tax 1,000,000 at 12,000,000 with dividends 3,000,000
#guard JpTax26.afterHaito 500000 5000000 1000000 == 400000
#guard JpTax26.afterHaito 50000 5000000 1000000 == 0
#guard JpTax26.afterHaito 1000000 12000000 3000000 == 800000
-- provenance: statute (児童扶養手当法第5条 with 施行令第2条の2 (自動改定): 全部支給 月額 46,690円 (2025年4月から) / 48,050円 (2026年4月から), 第2子加算 11,030円 / 11,350円, via anchors anchor_JpTax26_fuyoFY2025_a, anchor_JpTax26_fuyoFY2026_a): calendar 2026 = 3 months at the FY2025 amounts + 9 months at the FY2026 amounts, income 0, one and two children
#guard JpTax26.fuyoYearY 2026 1 0 [] == 572520
#guard JpTax26.fuyoYearY 2026 2 0 [] == 707760
-- provenance: statute (所得税法第86条 as amended for 2026 (合計所得金額 2,350万円以下 62万円, 2,400万円以下 48万円, 2,450万円以下 32万円, 2,500万円以下 16万円) and 租税特別措置法第41条の16の2 加算 (489万円以下 42万円, 655万円以下 5万円), via anchors anchor_JpTax26_kiso86_2026, anchor_JpTax26_kisoAddition2026, anchor_JpTax26_kisoKojo2026): 基礎控除 for 2026 at 合計所得金額 4,890,000 / 4,890,001 / 6,550,000 / 6,550,001 / 23,500,000 / 23,500,001 / 24,000,001 / 24,500,001 / 25,000,001
#guard JpTax26.kisoKojoY 2026 4890000 == 1040000
#guard JpTax26.kisoKojoY 2026 4890001 == 670000
#guard JpTax26.kisoKojoY 2026 6550000 == 670000
#guard JpTax26.kisoKojoY 2026 6550001 == 620000
#guard JpTax26.kisoKojoY 2026 23500000 == 620000
#guard JpTax26.kisoKojoY 2026 23500001 == 480000
#guard JpTax26.kisoKojoY 2026 24000001 == 320000
#guard JpTax26.kisoKojoY 2026 24500001 == 160000
#guard JpTax26.kisoKojoY 2026 25000001 == 0
-- provenance: statute (児童扶養手当法施行令第2条の4第2項: the income limit is raised by 38万円 for each 扶養親族 and by 53万円 for one aged 16 to 22 (特定扶養親族等), via anchor anchor_JpTax26_fuyoAddFor): dependants aged 10; 16 and 10; 23 and 22
#guard JpTax26.fuyoDepAdd [10] == 380000
#guard JpTax26.fuyoDepAdd [16, 10] == 910000
#guard JpTax26.fuyoDepAdd [23, 22] == 910000
-- provenance: statute (措置法第29条の4 (令和8年分): 給与所得控除 minimum 74万円, so wages 2,000,000 give 給与所得 1,260,000, via anchor anchor_JpTax26_kyuyoFormula2026; 地方税法 / 所得税法第28条第3項 as in force (minimum 69万円) for 住民税 on 2026 income: 1,310,000, via anchor anchor_JpTax26_kyuyoShotokuLocal2026; 措置法第41条の3の11第2項 所得金額調整控除: min(給与, 10万) + min(年金雑所得, 10万) - 10万, via anchor anchor_JpTax26_adjust2; 所得税法第35条第4項 65歳以上 110万円): (給与所得, 調整控除, 年金雑所得, 総所得金額) for wages 2,000,000 (national / local / OECD formula) and for wages 2,000,000 with a public pension of 1,500,000 at 70
#guard JpTax26.incomeParts { age := 40, wages := 2000000, business := 0, pension := 0, rental := 0, dividends := 0, ideco := 0, donations := 0, socialIns := 0, childUnder23 := false, singleParent := false, singleParentMother := false, spouse := none, dependants := [], year := 2026 } == (1260000, 0, 0, 1260000)
#guard JpTax26.incomeParts { age := 40, wages := 2000000, business := 0, pension := 0, rental := 0, dividends := 0, ideco := 0, donations := 0, socialIns := 0, childUnder23 := false, singleParent := false, singleParentMother := false, spouse := none, dependants := [], year := 2026 } true == (1310000, 0, 0, 1310000)
#guard JpTax26.incomeParts { age := 40, wages := 2000000, business := 0, pension := 0, rental := 0, dividends := 0, ideco := 0, donations := 0, socialIns := 0, childUnder23 := false, singleParent := false, singleParentMother := false, spouse := none, dependants := [], year := 2026, oecdKyuyo := true } == (1260000, 0, 0, 1260000)
#guard JpTax26.incomeParts { age := 70, wages := 2000000, business := 0, pension := 1500000, rental := 0, dividends := 0, ideco := 0, donations := 0, socialIns := 0, childUnder23 := false, singleParent := false, singleParentMother := false, spouse := none, dependants := [], year := 2026 } == (1260000, 100000, 400000, 1560000)
-- B5 statute tests: end
