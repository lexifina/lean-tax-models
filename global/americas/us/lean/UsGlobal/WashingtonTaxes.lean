import UsGlobal.TableAnchorsWa
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Washington capital gains excise tax: the whole RCW 82.87 computation on stated amounts (usb3, 30 Nov 2026)

Official text: RCW chapter 82.87 as in force (app.leg.wa.gov/rcw/default.aspx?cite=82.87&full=true, held copy
`exchange/law/US/wa_cg_rcw.body`, incl. 2025 c 409 and 2026 c 191); DOR capital gains page (read 2026-11-30):
"The standard deduction for 2025 is $278,000", "Charitable donations in excess of $278,000 for 2025",
"cannot exceed $111,000 for 2025". Years 2025 and 2026.

Optional and absent by default: a line without `waCapitalGains` gives no charge and changes nothing.
The narrower brokerage-sale path in `States.waCapitalCharges` stays as it was; it refuses a household that carries
`waCapitalGains` (its key list), so the two never charge the same gain.

| Key (household or line top level) | Provision |
|---|---|
| `waCapitalGains.longTermGain`: long-term capital gain or loss allocated to Washington (RCW 82.87.100(1): intangibles by domicile at sale, tangible property by situs), every sale of the year netted | RCW 82.87.020, .040(1) |
| `exemptGains.{realEstate, entityRealEstate, retirementAccount, condemnation, livestock, depreciableProperty, timber, commercialFishing, autoDealerGoodwill}`: the gain or loss of exempt sales included in `longTermGain` | RCW 82.87.050(1)-(9) |
| `familyBusinessGain` with `familyBusinessQualified` true (the five-year holding, material participation and revenue tests established) | RCW 82.87.060(3), .070 |
| `charitableDonations` (to qualified organisations principally directed and managed in Washington) | RCW 82.87.060(4), .080 |
| `otherStateGain`, `otherStateTaxPaid` | RCW 82.87.100(2) |
| `boTaxOnSale` (B&O tax imposed under chapter 82.04 RCW on the same sale) | RCW 82.87.160 |
| `returns`: [one object as above per spouse or domestic partner filing separately, each with `standardDeductionClaimed`] | RCW 82.87.060(1): one combined standard deduction |
-/
namespace UsGlobal.WashingtonTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- RCW 82.87.060(1), .150; DOR: $278,000 for 2025; $290,000 for 2026 (DOR updated amounts, as
`States.waCapitalDeduction`). -/
def stdDeduction (year : Nat) : Int := if year ≥ 2026 then 290000 else 278000

/-- RCW 82.87.080(1), .150: the minimum qualifying donation is $250,000 indexed by the same factor as the standard
deduction (DOR: "in excess of $278,000 for 2025"). -/
def charityFloor (year : Nat) : Int := stdDeduction year

/-- RCW 82.87.080(2), .150: at most $100,000 indexed (DOR: "$111,000 for 2025"). 2026: $111,000 times the CPI factor
that took $278,000 to $290,000 (between 1.04137 and 1.04496), rounded to the nearest $1,000 = $116,000. -/
def charityCap (year : Nat) : Int := if year ≥ 2026 then 116000 else 111000

def exemptKeys : List String := ["realEstate", "entityRealEstate", "retirementAccount", "condemnation", "livestock",
  "depreciableProperty", "timber", "commercialFishing", "autoDealerGoodwill"]

/-- RCW 82.87.040(1)(a): seven percent of Washington capital gains; (1)(b), from January 1, 2025: an additional
2.90 percent of the portion exceeding $1,000,000. Whole dollars, half up. -/
def taxOn (taxable : Int) : Int := divR .halfUp (pos taxable * 700 + pos (taxable - 1000000) * 290) BP

structure Result where
  gains : Int
  relieved : Int
  gross : Int
  credit : Int
  stdUsed : Int

def compute (year : Nat) (o : Json) (stdLeft : Int) : Result :=
  let ex := o.getObjValD TaxKernel.K.«exemptGains».name
  -- RCW 82.87.050: "This chapter does not apply to the sale or exchange of" the listed assets: gains and losses
  -- of those sales are taken out of the netted long-term gain.
  let gains := TaxKernel.K.«longTermGain».int o - exemptKeys.foldl (fun s k => s + intField ex k) 0
  -- RCW 82.87.060(1): $250,000 indexed per individual; spouses or domestic partners: combined, joint or separate.
  let std := if TaxKernel.K.«standardDeductionClaimed».has o then min stdLeft (pos (TaxKernel.K.«standardDeductionClaimed».int o)) else stdLeft
  -- RCW 82.87.070(1): adjusted capital gain from the sale of a qualified family-owned small business.
  let fam := if TaxKernel.K.«familyBusinessQualified».bool o then pos (TaxKernel.K.«familyBusinessGain».int o) else 0
  -- RCW 82.87.080(1)-(3): donations above the floor, up to the cap, no carry forward or back.
  let char := min (charityCap year) (pos (TaxKernel.K.«charitableDonations».int o - charityFloor year))
  -- RCW 82.87.040(3): gains below zero: no tax due and no carryover.
  let relieved := if gains ≤ 0 then 0 else pos (gains - std - fam - char)
  let gross := taxOn relieved
  -- RCW 82.87.100(2)(a): lesser of the tax under this chapter derived from the assets taxed elsewhere (here: the
  -- tax in proportion of those gains to the Washington capital gains) and the tax paid there; nonrefundable, no carry.
  let og := min (pos (TaxKernel.K.«otherStateGain».int o)) (pos gains)
  let derived := if gains ≤ 0 then 0 else divR .halfUp (gross * og) gains
  let c1 := min derived (pos (TaxKernel.K.«otherStateTaxPaid».int o))
  -- RCW 82.87.160(1)-(2): from tax year 2025, equal to the B&O tax on the same sale, not above the tax, nonrefundable.
  let c2 := min (pos (TaxKernel.K.«boTaxOnSale».int o)) (pos (gross - c1))
  { gains, relieved, gross, credit := c1 + c2, stdUsed := if gains ≤ 0 then 0 else min std gains }

def input (g : CanonGlobal) : Option Json :=
  if TaxKernel.K.«waCapitalGains».has g.household.raw then some (g.household.raw.getObjValD TaxKernel.K.«waCapitalGains».name)
  else if TaxKernel.K.«waCapitalGains».has g.raw then some (g.raw.getObjValD TaxKernel.K.«waCapitalGains».name) else none

def statute : String :=
  "RCW 82.87.040(1)(a)-(b), (3), .050(1)-(9), .060(1), (3), (4), .070, .080, .100(2), .150, .160 (2025 c 409; 2026 c 191); DOR standard deduction and charitable amounts 2025 $278,000 / $111,000, 2026 $290,000 / $116,000 (indexed)"

def charges (g : CanonGlobal) : List Charge :=
  match input g with
  | none => []
  | some o =>
    if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
    let rets := if TaxKernel.K.«returns».has o then arr (o.getObjValD TaxKernel.K.«returns».name) else [o]
    let step := fun (acc : Int × List Charge) (p : Json × Nat) =>
      let r := compute g.year p.1 acc.1
      (pos (acc.1 - r.stdUsed),
       acc.2 ++ [charge .pit "Washington capital gains excise tax" r.gains (fun _ => r.relieved) (fun _ => r.gross)
        (credit := r.credit) (event := if rets.length > 1 then s!"return {p.2 + 1}" else "annual capital gains")
        (level := .state) (statute := statute)])
    (rets.zipIdx.foldl step (stdDeduction g.year, [])).2

def family : Family :=
  { name := "1100 Washington capital gains excise tax (RCW 82.87, stated amounts)", covers := [.pit],
    run := fun _ g _ => charges g }

/-! ## Business and occupation tax on stated gross amounts (company `waBo`)

RCW 82.04.250(1) (retailing 0.471 %), 82.04.270 (wholesaling 0.484 %), 82.04.240 (manufacturing 0.484 %),
82.04.230 (extracting 0.484 %), 82.04.290(1) (qualifying international investment management 0.275 %),
82.04.290(2)(a) as amended by 2025 c 420 s 109 (in force October 1, 2025): 1.5 % below $1,000,000 of prior-year
service gross income, 1.75 % from $1,000,000 to below $5,000,000, 2.1 % otherwise, affiliated groups aggregated.
The service rates before October 1, 2025 were not read: a 2025 line taxes services only with `fromOct2025` true.
Keys: `retailing`, `wholesaling`, `manufacturing`, `extracting`, `intlInvestmentMgmt`, `services`,
`priorYearServiceGross`, `affiliatedPriorYearServiceGross` (the group's aggregate, when affiliated), `fromOct2025`.
No credits (small business credit, multiple activities credit) and no surcharges are applied. -/

def boRate (key : String) : Int :=
  if key == "retailing" then 471 else if key == "intlInvestmentMgmt" then 275 else 484

/-- RCW 82.04.290(2)(a)(i)-(iii), rate in hundred-thousandths, as written: (ii)(B) 1.5 % when the person's own
prior-year amount is below $1,000,000 (and an affiliated group's aggregate too); (i) 1.75 % when the own amount is
from $1,000,000 to below $5,000,000 (and the group's below $5,000,000); otherwise (iii) 2.1 % (so an own amount
below $1,000,000 in a group of $1,000,000 or more falls under (iii) as the text reads). -/
def serviceRate (prior group : Int) : Int :=
  if prior < 1000000 && group < 1000000 then 1500
  else if prior ≥ 1000000 && prior < 5000000 && group < 5000000 then 1750 else 2100

def boCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || !TaxKernel.K.«waBo».has c || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD TaxKernel.K.«waBo».name
  if TaxKernel.K.«applySmallBusinessCredit».bool o || TaxKernel.K.«reportingPeriodMonths».has o || TaxKernel.K.«reportingPeriod».has o then [] else
  let cls := ["retailing", "wholesaling", "manufacturing", "extracting", "intlInvestmentMgmt"].filter (has o ·)
  (cls.map fun k =>
    let b := pos (intField o k)
    charge .other s!"Washington B&O tax ({k})" b id (fun x => divR .halfUp (x * boRate k) 100000) (level := .state)
      (statute := s!"RCW {if k == "retailing" then "82.04.250(1)" else if k == "wholesaling" then "82.04.270" else if k == "manufacturing" then "82.04.240" else if k == "extracting" then "82.04.230" else "82.04.290(1)"}: {boRate k}/100000 of gross; {g.year}"))
  ++ (if !TaxKernel.K.«services».has o || (g.year == 2025 && !TaxKernel.K.«fromOct2025».bool o) then [] else
    let prior := pos (TaxKernel.K.«priorYearServiceGross».int o)
    let group := if TaxKernel.K.«affiliatedPriorYearServiceGross».has o then pos (TaxKernel.K.«affiliatedPriorYearServiceGross».int o) else prior
    let r := serviceRate prior group
    [charge .other "Washington B&O tax (service and other activities)" (pos (TaxKernel.K.«services».int o)) id
      (fun x => divR .halfUp (x * r) 100000) (level := .state)
      (statute := s!"RCW 82.04.290(2)(a)(i)-(iii) (2025 c 420 s 109, from October 1, 2025): {r}/100000 on prior-year service gross {prior} (group {group}); {g.year}")])

def boFamily : Family :=
  { name := "6000 Washington business and occupation tax (stated gross amounts)", covers := [.other],
    run := fun _ g _ => boCharges g }

/-! ## WA Cares and paid family and medical leave premiums on stated wages

Household `waEmployeePremiums` {`wages`, `waCaresExempt`, `pfmlTotalRateBp`, `pfmlFamilyShareBp`}; company `waPfml`
{`wages`: [per employee], `employeesInWa`, `pfmlTotalRateBp`, `pfmlFamilyShareBp`}.
RCW 50B.04.080(1): ".58 percent of the individual's wages", from 2026 set by the pension funding council "at a rate
no greater than .58 percent" (applied: 0.58 %, or `waCaresRateBp` when stated), no wage cap.
RCW 50A.10.030(2)-(6): the total premium rate is set by the commissioner each year (stated input); wages subject up
to the social security maximum (2025 $176,100, 2026 $184,500); the employee bears up to the family premium plus
45 % of the medical premium; employers with fewer than 50 employees in the state owe no employer portion. -/

def ssWageBase (year : Nat) : Int := if year ≥ 2026 then 184500 else 176100

/-- Employee and employer shares of the PFML premium (whole dollars, half up). -/
def pfmlShares (year : Nat) (wages rateBp familyBp : Int) : Int × Int :=
  let w := min (pos wages) (ssWageBase year)
  let total := w * rateBp                    -- in units of 1/10000 dollar
  let family := divR .halfUp (total * familyBp) BP
  let medical := total - family
  let employee := family + divR .halfUp (medical * 45) 100
  (divR .halfUp employee BP, divR .halfUp (total - employee) BP)

def premiumCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  let h := g.household.raw
  let hh := if g.entity != .company && TaxKernel.K.«waEmployeePremiums».has h then
    let o := h.getObjValD TaxKernel.K.«waEmployeePremiums».name
    let w := pos (TaxKernel.K.«wages».int o)
    let careBp := if TaxKernel.K.«waCaresRateBp».has o then TaxKernel.K.«waCaresRateBp».int o else 58
    (if TaxKernel.K.«waCaresExempt».bool o then [] else
      [charge .sscEmployee "WA Cares long-term services premium (employee)" w id (fun b => divR .halfUp (b * careBp) BP)
        (level := .state) (statute := s!"RCW 50B.04.080(1): {careBp} bp of all wages, no cap; {g.year}")])
    ++ (if !TaxKernel.K.«pfmlTotalRateBp».has o then [] else
      let (emp, _) := pfmlShares g.year w (TaxKernel.K.«pfmlTotalRateBp».int o) (TaxKernel.K.«pfmlFamilyShareBp».int o)
      [flatCharge .sscEmployee "Washington paid family and medical leave premium (employee)" emp (level := .state)
        (base := min w (ssWageBase g.year))
        (statute := s!"RCW 50A.10.030(2)-(4): stated total rate {TaxKernel.K.«pfmlTotalRateBp».int o} bp, family share {TaxKernel.K.«pfmlFamilyShareBp».int o} bp; employee: family + 45 % of medical; wages to {ssWageBase g.year}")])
  else []
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let co := if g.entity == .company && TaxKernel.K.«waPfml».has c then
    let o := c.getObjValD TaxKernel.K.«waPfml».name
    if TaxKernel.K.«employeesInWa».int o < 50 then [] else
    let ws := (arr (o.getObjValD TaxKernel.K.«wages».name)).map (fun w => match w with | .num n => numToInt n | _ => 0)
    let er := ws.foldl (fun s w => s + (pfmlShares g.year w (TaxKernel.K.«pfmlTotalRateBp».int o) (TaxKernel.K.«pfmlFamilyShareBp».int o)).2) 0
    [flatCharge .sscEmployer "Washington paid family and medical leave premium (employer)" er (level := .state)
      (bearer := .employer) (statute := s!"RCW 50A.10.030(3), (5)(a): employer pays the medical premium not deducted (55 %); 50 or more employees in the state; {g.year}")]
  else []
  hh ++ co

def premiumFamily : Family :=
  { name := "2100 WA Cares and Washington paid family and medical leave premiums (stated wages)",
    covers := [.sscEmployee, .sscEmployer], run := fun _ g _ => premiumCharges g }



/-!
## 2026 Washington real property levies, employer UI schedule, and state-fund workers' compensation (uso12)
Official sources fetched 2026-12-04:
- RCW 84.52.010 ("The rate percent of all taxes ... must be determined, calculated and fixed by the county assessors ... upon the assessed valuation"), https://app.leg.wa.gov/RCW/default.aspx?cite=84.52.010
- RCW 84.56.010 ("taxes levied and extended" on certified rolls), https://app.leg.wa.gov/RCW/default.aspx?cite=84.56.010
- WAC 458-19-005(2)(n) ("Levy rate means the dollar amount per thousand dollars of assessed value applied to taxable property within a taxing district"), https://app.leg.wa.gov/WAC/default.aspx?cite=458-19-005
- RCW 84.52.065(1)-(2) ("a tax of $3.60 per $1,000 of assessed value upon the assessed valuation of all taxable property within the state adjusted to the state equalized value in accordance with the indicated ratio fixed by the state department", subject to RCW 84.55.010), https://app.leg.wa.gov/RCW/default.aspx?cite=84.52.065
- RCW 50.29.025(1)(a)-(b) (40-class array calculation factor rate 0.00% to 5.40%, graduated social cost factor 40% to 120% of flat social cost factor, 6.00% combined cap or 5.40% for specified NAICS) and RCW 50.24.010; 2026 taxable wage base $78,200 (US DOL Significant Provisions of State UI Laws, Jan 2026), https://app.leg.wa.gov/RCW/default.aspx?cite=50.29.025
- RCW 51.16.035, RCW 51.16.140(1)-(2) (employer deducts 1/2 medical aid; Accident Fund 100% employer), RCW 51.32.090(6) (Stay at Work up to 1/2 from workers), RCW 51.32.073(1); WAC 296-17-895 (2026 hourly base rates, WSR 25-24-041 eff. 1/1/2026) and WAC 296-17-920 ("95.6 mils ($0.0956) shall be retained by each employer from the earnings of each worker ... matched in an equal amount by each employer", WSR 25-24-041 eff. 1/1/2026), https://app.leg.wa.gov/WAC/default.aspx?cite=296-17-895

All new families are guarded to `g.year == 2026` and fire only when their explicit optional key (`waProperty`,
`waStateSchoolLevy`, `waEmployerUi`, `waWorkersComp`) is present; unkeyed households/companies and prior years are unchanged.
-/

def numScaled (j : Json) (k : String) (scale : Nat) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    if scale >= n.exponent then n.mantissa * (10 ^ (scale - n.exponent))
    else divR .halfUp n.mantissa (10 ^ (n.exponent - scale))
  | _ => 0

def targetObj (g : CanonGlobal) (k : String) : Option Json :=
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity == .company && has c k then some (c.getObjValD k)
  else if g.entity != .company && has h k then some (h.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else none

/-- State common school levy Parts 1 and 2 (RCW 84.52.065(1)-(2)), 2026.
Rates are in $/1,000 scaled by 100,000 (E5); statutory Part 1+2 ceiling is $3.60/$1,000 (360000 E5).
`indicatedRatio` (default 1.0000) adjusts assessed value to state equalized value. -/
def stateSchoolCharges (o : Json) : List Charge :=
  let av := pos (TaxKernel.K.«assessedValue».int o)
  let indE4 := if TaxKernel.K.«indicatedRatio».has o then pos (numScaled o "indicatedRatio" 4) else 10000
  let eqBase := if indE4 > 0 && indE4 != 10000 then divR .halfUp (av * 10000) indE4 else av
  let p1Raw :=
    if TaxKernel.K.«part1RatePer1000E5».has o then pos (TaxKernel.K.«part1RatePer1000E5».int o)
    else if TaxKernel.K.«part1RatePer1000».has o then pos (numScaled o "part1RatePer1000" 5)
    else if TaxKernel.K.«stateSchoolPart1RatePer1000».has o then pos (numScaled o "stateSchoolPart1RatePer1000" 5)
    else if TaxKernel.K.«useStatutoryCap».bool o then 360000
    else 0
  let p2Raw :=
    if TaxKernel.K.«seniorExempt».bool o then 0
    else if TaxKernel.K.«part2RatePer1000E5».has o then pos (TaxKernel.K.«part2RatePer1000E5».int o)
    else if TaxKernel.K.«part2RatePer1000».has o then pos (numScaled o "part2RatePer1000" 5)
    else if TaxKernel.K.«stateSchoolPart2RatePer1000».has o then pos (numScaled o "stateSchoolPart2RatePer1000" 5)
    else 0
  let p1E5 := min p1Raw 360000
  let p2E5 := min p2Raw (pos (360000 - p1E5))
  let county := if TaxKernel.K.«county».str o != "" then TaxKernel.K.«county».str o else "Washington"
  let c1 := if p1E5 > 0 then
      [charge .propertyRecurrent "Washington state common school property levy (Part 1)" eqBase id
        (fun b => divR .halfUp (b * p1E5) 100000000) (level := .state)
        (statute := s!"RCW 84.52.065(1): state common school levy Part 1 on state-equalized value ({county} County, 2026; statutory cap $3.60/$1,000 subject to RCW 84.55.010)")]
    else []
  let c2 := if p2E5 > 0 then
      [charge .propertyRecurrent "Washington state common school property levy (Part 2)" eqBase id
        (fun b => divR .halfUp (b * p2E5) 100000000) (level := .state)
        (statute := s!"RCW 84.52.065(2): state common school levy Part 2 on state-equalized value ({county} County, 2026; senior residence exempt under RCW 84.36.381)")]
    else []
  c1 ++ c2

/-- Combined real property levy for any Washington county (RCW 84.52.010; RCW 84.56.010; WAC 458-19-005(2)(n))
and State common school levy Parts 1 & 2 (RCW 84.52.065(1)-(2)), tax year 2026 only. -/
def waPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let fromProp := match targetObj g "waProperty" with
    | none => []
    | some o =>
      let av := pos (TaxKernel.K.«assessedValue».int o)
      let rateE5 :=
        if TaxKernel.K.«combinedLevyRatePer1000E5».has o then pos (TaxKernel.K.«combinedLevyRatePer1000E5».int o)
        else if TaxKernel.K.«combinedLevyRatePer1000».has o then pos (numScaled o "combinedLevyRatePer1000" 5)
        else if TaxKernel.K.«localLevyRatePer1000».has o then pos (numScaled o "localLevyRatePer1000" 5)
        else 0
      let county := if TaxKernel.K.«county».str o != "" then TaxKernel.K.«county».str o else "Washington"
      let code := TaxKernel.K.«levyCode».str o
      let codeNote := if code != "" then s!" levy code {code}" else ""
      let loc := if rateE5 > 0 && av > 0 then
          [charge .propertyRecurrent s!"Washington real property levy ({county} County)" av id
            (fun b => divR .halfUp (b * rateE5) 100000000) (level := .local)
            (statute := s!"RCW 84.52.010, 84.56.010; WAC 458-19-005(2)(n): certified combined levy rate ({county} County{codeNote}), 2026")]
        else []
      loc ++ stateSchoolCharges o
  let fromSchool := match targetObj g "waStateSchoolLevy" with
    | none => []
    | some o => stateSchoolCharges o
  fromProp ++ fromSchool

def waPropertyFamily : Family :=
  { name := "4105 Washington real property and state common school levies (2026)",
    covers := [.propertyRecurrent], run := fun _ g _ => waPropertyCharges g }

/-- RCW 50.29.025(1)(a)(ii): 40-class array calculation factor rate in basis points (100 bp = 1.00%). -/
def uiArrayRateBp (rateClass : Int) : Int :=
  match rateClass with
  | 1 => 0   | 2 => 11  | 3 => 22  | 4 => 33  | 5 => 43
  | 6 => 54  | 7 => 65  | 8 => 76  | 9 => 88  | 10 => 101
  | 11 => 114 | 12 => 128 | 13 => 141 | 14 => 154 | 15 => 167
  | 16 => 180 | 17 => 194 | 18 => 207 | 19 => 220 | 20 => 238
  | 21 => 250 | 22 => 263 | 23 => 275 | 24 => 288 | 25 => 300
  | 26 => 313 | 27 => 325 | 28 => 338 | 29 => 350 | 30 => 363
  | 31 => 375 | 32 => 400 | 33 => 425 | 34 => 450 | 35 => 475
  | 36 => 500 | 37 => 515 | 38 => 525 | 39 => 530 | _ => 540

/-- RCW 50.29.025(1)(b)(ii)(A)-(U): graduated social cost factor multiplier (percentage of flat social cost factor). -/
def uiSocialMultPct (rateClass : Int) : Int :=
  let c := max 1 (min 40 rateClass)
  if c <= 20 then 40 + 4 * (c - 1) else 120

/-- RCW 50.29.025(1)(a)-(b): combined UI contribution rate in 10^-6 (E6, i.e., 10000 = 1.0000%).
`flatSocialBp` is the flat social cost factor in bp (default statutory floor 60 bp = 0.60% under RCW 50.29.025(1)(b)(i)(C)). -/
def uiCombinedRateE6 (rateClass flatSocialBp : Int) (agFoodNaics : Bool) : Int :=
  let c := max 1 (min 40 rateClass)
  let arrE6 := uiArrayRateBp c * 100
  let socE6 := pos flatSocialBp * uiSocialMultPct c
  let capE6 := if agFoodNaics then 54000 else 60000
  min (arrE6 + socE6) capE6

/-- RCW 50.24.010; DOL Significant Provisions Jan 2026: 2026 Washington UI taxable wage base is $78,200. -/
def uiWageBase2026 : Int := 78200

def waEmployerUiCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match targetObj g "waEmployerUi" with
  | none => []
  | some o =>
    let rc := if TaxKernel.K.«uiRateClass».has o then max 1 (min 40 (TaxKernel.K.«uiRateClass».int o)) else 1
    let flatBp :=
      if TaxKernel.K.«flatSocialRateBp».has o then pos (TaxKernel.K.«flatSocialRateBp».int o)
      else if TaxKernel.K.«flatSocialRatePct».has o then pos (numScaled o "flatSocialRatePct" 2)
      else 60
    let ag := TaxKernel.K.«agFoodNaics».bool o
    let rateE6 := uiCombinedRateE6 rc flatBp ag
    let taxable :=
      if TaxKernel.K.«wages».has o then
        (arr (o.getObjValD TaxKernel.K.«wages».name)).foldl (fun s w =>
          let v := match w with | .num n => numToInt n | _ => 0
          s + min (pos v) uiWageBase2026) 0
      else
        min (pos (TaxKernel.K.«employerWages».int o)) uiWageBase2026
    let due := divR .halfUp (taxable * rateE6) 1000000
    [flatCharge .sscEmployer "Washington employer unemployment insurance tax" due (level := .state)
      (base := taxable) (bearer := .employer)
      (statute := s!"RCW 50.29.025(1)(a)-(b), 50.24.010: rate class {rc} (array {uiArrayRateBp rc} bp + {uiSocialMultPct rc}% of {flatBp} bp flat social, capped at {if ag then "5.40%" else "6.00%"}); 2026 taxable wage base $78,200")]

def waUiFamily : Family :=
  { name := "2105 Washington employer unemployment insurance experience and social tax (2026)",
    covers := [.sscEmployer], run := fun _ g _ => waEmployerUiCharges g }

/-- WAC 296-17-895 (WSR 25-24-041, eff. Jan 1, 2026): hourly base rates in $0.0001/hr (E4) for
(Accident Fund, Stay at Work, Medical Aid Fund). -/
def wcBaseRates2026 (riskClass : String) : Option (Int × Int × Int) :=
  match riskClass with
  -- construction classes 0101-0901 added 11 Dec 2026: missing, so those classes silently got no charge
  | "0101" => some (13208, 196, 4956)
  | "0103" => some (16131, 236, 8489)
  | "0104" => some (15414, 230, 4651)
  | "0105" => some (14139, 208, 6629)
  | "0106" => some (44572, 652, 23006)
  | "0107" => some (12575, 187, 4526)
  | "0108" => some (15414, 230, 4651)
  | "0112" => some (10200, 150, 4499)
  | "0201" => some (34558, 517, 9231)
  | "0202" => some (29495, 440, 8434)
  | "0210" => some (16526, 246, 5367)
  | "0212" => some (17613, 261, 6900)
  | "0214" => some (25712, 385, 6734)
  | "0217" => some (15111, 224, 5738)
  | "0219" => some (9792, 145, 3683)
  | "0301" => some (13253, 194, 6452)
  | "0302" => some (25695, 382, 8412)
  | "0303" => some (28953, 430, 9820)
  | "0306" => some (11964, 178, 4168)
  | "0307" => some (12948, 192, 4699)
  | "0308" => some (8301, 121, 4614)
  | "0403" => some (22458, 333, 8073)
  | "0502" => some (13987, 207, 5190)
  | "0504" => some (25120, 372, 9725)
  | "0507" => some (37862, 556, 17600)
  | "0508" => some (24302, 363, 6658)
  | "0509" => some (15806, 237, 3774)
  | "0510" => some (31145, 459, 13422)
  | "0511" => some (25332, 377, 8562)
  | "0512" => some (16922, 250, 7156)
  | "0513" => some (13535, 200, 5441)
  | "0514" => some (19951, 295, 7955)
  | "0516" => some (19645, 291, 7621)
  | "0517" => some (24363, 361, 8972)
  | "0518" => some (18461, 275, 6074)
  | "0519" => some (27798, 413, 9255)
  | "0521" => some (11842, 175, 5033)
  | "0601" => some (9472, 141, 2845)
  | "0602" => some (13695, 206, 3006)
  | "0603" => some (14684, 219, 4106)
  | "0604" => some (13737, 202, 6637)
  | "0606" => some (8475, 125, 3641)
  | "0607" => some (11389, 169, 4424)
  | "0608" => some (6056, 90, 2097)
  | "0701" => some (12565, 188, 3357)
  | "0803" => some (9901, 147, 3548)
  | "0901" => some (18461, 275, 6074)
  | "1002" => some (11301, 167, 4653)
  | "1003" => some (8837, 130, 3758)
  | "1004" => some (9586, 143, 2661)
  | "1005" => some (83628, 1235, 34430)
  | "1006" => some (4053, 60, 1667)
  | "1007" => some (5011, 74, 2181)
  | "1101" => some (14529, 215, 6018)
  | "1102" => some (27788, 415, 8080)
  | "1103" => some (15619, 231, 5962)
  | "1104" => some (9282, 136, 4787)
  | "1105" => some (11438, 169, 4479)
  | "1106" => some (5596, 81, 3172)
  | "1108" => some (9734, 143, 4426)
  | "1109" => some (32373, 481, 11108)
  | "1301" => some (9745, 144, 4066)
  | "1303" => some (6714, 100, 2400)
  | "1304" => some (294, 4, 108)
  | "1305" => some (7966, 118, 2630)
  | "1401" => some (4996, 73, 2915)
  | "1404" => some (11691, 170, 6549)
  | "1405" => some (12136, 179, 5438)
  | "1407" => some (12575, 185, 5437)
  | "1408" => some (5168, 69, 2251)
  | "1501" => some (15107, 224, 5280)
  | "1507" => some (6646, 97, 3437)
  | "1701" => some (11762, 174, 4827)
  | "1702" => some (22789, 342, 4869)
  | "1703" => some (16574, 248, 4724)
  | "1704" => some (11762, 174, 4827)
  | "1801" => some (9717, 145, 3150)
  | "1802" => some (15548, 231, 5041)
  | "2002" => some (11687, 173, 4761)
  | "2004" => some (8689, 127, 4901)
  | "2007" => some (9699, 142, 4817)
  | "2008" => some (4204, 62, 1994)
  | "2009" => some (5276, 77, 3158)
  | "2101" => some (9127, 133, 5068)
  | "2102" => some (9366, 137, 5110)
  | "2103" => some (23072, 340, 9893)
  | "2104" => some (4686, 66, 4321)
  | "2105" => some (14606, 216, 5686)
  | "2106" => some (8341, 122, 4531)
  | "2201" => some (4849, 70, 3107)
  | "2202" => some (13871, 205, 5458)
  | "2203" => some (7733, 112, 4546)
  | "2204" => some (4849, 70, 3107)
  | "2401" => some (6714, 99, 2676)
  | "2903" => some (8819, 128, 5161)
  | "2904" => some (10012, 148, 4311)
  | "2905" => some (8028, 117, 4760)
  | "2906" => some (8214, 120, 4100)
  | "2907" => some (5971, 86, 3796)
  | "2908" => some (10745, 156, 6221)
  | "2909" => some (6247, 91, 3784)
  | "3101" => some (11904, 175, 5463)
  | "3102" => some (5196, 77, 1945)
  | "3103" => some (5521, 81, 2354)
  | "3104" => some (11468, 168, 5948)
  | "3105" => some (12268, 179, 6922)
  | "3303" => some (5949, 87, 2789)
  | "3304" => some (10348, 151, 5546)
  | "3309" => some (6531, 96, 2848)
  | "3402" => some (6641, 97, 3380)
  | "3403" => some (2239, 33, 1090)
  | "3404" => some (8746, 129, 3923)
  | "3405" => some (3765, 55, 2003)
  | "3406" => some (3790, 56, 1891)
  | "3407" => some (15595, 232, 4905)
  | "3408" => some (4127, 61, 1742)
  | "3409" => some (2520, 37, 1449)
  | "3410" => some (2520, 37, 1449)
  | "3411" => some (7552, 112, 3105)
  | "3412" => some (10882, 162, 3444)
  | "3414" => some (13083, 193, 5256)
  | "3415" => some (22006, 325, 9201)
  | "3501" => some (4846, 71, 2733)
  | "3503" => some (5678, 83, 2857)
  | "3506" => some (12746, 189, 4433)
  | "3509" => some (7733, 114, 3498)
  | "3510" => some (5329, 77, 3373)
  | "3511" => some (12422, 182, 6562)
  | "3512" => some (5098, 74, 2996)
  | "3513" => some (8103, 120, 3434)
  | "3602" => some (1417, 21, 706)
  | "3603" => some (7270, 106, 3795)
  | "3604" => some (14232, 208, 7155)
  | "3605" => some (6641, 97, 3380)
  | "3701" => some (5196, 77, 1945)
  | "3702" => some (4549, 66, 2611)
  | "3708" => some (10165, 150, 4523)
  | "3802" => some (2814, 41, 1539)
  | "3808" => some (5852, 86, 2535)
  | "3901" => some (1779, 26, 1254)
  | "3902" => some (7897, 115, 4577)
  | "3903" => some (11637, 169, 6745)
  | "3905" => some (1893, 27, 1294)
  | "3906" => some (7970, 116, 4469)
  | "3909" => some (3973, 57, 2586)
  | "4101" => some (2623, 38, 1572)
  | "4103" => some (9308, 136, 5180)
  | "4107" => some (3089, 46, 1123)
  | "4108" => some (3218, 47, 1627)
  | "4109" => some (3320, 48, 1866)
  | "4201" => some (15848, 237, 4055)
  | "4301" => some (11625, 169, 6856)
  | "4302" => some (12820, 189, 5791)
  | "4304" => some (11130, 161, 7437)
  | "4305" => some (21294, 316, 7369)
  | "4401" => some (5949, 87, 2789)
  | "4402" => some (10503, 155, 4341)
  | "4404" => some (9333, 137, 4800)
  | "4501" => some (2422, 35, 1292)
  | "4502" => some (922, 14, 383)
  | "4504" => some (1987, 29, 1446)
  | "4802" => some (7623, 111, 4047)
  | "4803" => some (6217, 89, 4660)
  | "4804" => some (8493, 124, 4434)
  | "4805" => some (5233, 75, 3659)
  | "4806" => some (2082, 30, 1384)
  | "4808" => some (8489, 124, 4335)
  | "4809" => some (3898, 56, 2450)
  | "4810" => some (3650, 53, 2179)
  | "4811" => some (6969, 100, 4996)
  | "4812" => some (6568, 96, 3229)
  | "4813" => some (5044, 73, 3525)
  | "4900" => some (2374, 35, 869)
  | "4901" => some (721, 11, 242)
  | "4902" => some (1027, 15, 411)
  | "4903" => some (3474, 51, 1294)
  | "4904" => some (209, 3, 99)
  | "4905" => some (6285, 91, 3829)
  | "4906" => some (1923, 28, 786)
  | "4907" => some (744, 11, 573)
  | "4908" => some (1258, 18, 1136)
  | "4909" => some (503, 7, 455)
  | "4910" => some (8027, 118, 3553)
  | "4911" => some (1157, 17, 452)
  | "5001" => some (150755, 2253, 41495)
  | "5002" => some (9413, 139, 3892)
  | "5003" => some (47330, 706, 13934)
  | "5004" => some (14850, 217, 7653)
  | "5005" => some (17918, 267, 5382)
  | "5006" => some (21857, 326, 6231)
  | "5101" => some (15154, 225, 5280)
  | "5103" => some (13597, 199, 7204)
  | "5106" => some (13597, 199, 7204)
  | "5108" => some (13429, 199, 5101)
  | "5109" => some (7366, 109, 2915)
  | "5201" => some (4187, 61, 2330)
  | "5204" => some (20646, 309, 5691)
  | "5206" => some (5532, 82, 2302)
  | "5207" => some (2580, 37, 1717)
  | "5208" => some (8442, 124, 4211)
  | "5209" => some (8349, 123, 3955)
  | "5300" => some (1403, 21, 588)
  | "5301" => some (336, 5, 174)
  | "5302" => some (109, 2, 38)
  | "5305" => some (819, 12, 353)
  | "5306" => some (697, 10, 301)
  | "5307" => some (11857, 176, 4268)
  | "5308" => some (1572, 23, 887)
  | "6103" => some (1398, 20, 959)
  | "6104" => some (6052, 89, 2846)
  | "6105" => some (9952, 148, 3515)
  | "6107" => some (2182, 31, 2012)
  | "6108" => some (3791, 55, 2614)
  | "6109" => some (2333, 35, 859)
  | "6110" => some (7933, 118, 2606)
  | "6120" => some (6587, 98, 2139)
  | "6121" => some (8370, 124, 2905)
  | "6201" => some (8404, 124, 3754)
  | "6202" => some (14132, 207, 7170)
  | "6203" => some (1279, 18, 1218)
  | "6204" => some (1809, 26, 1143)
  | "6205" => some (3033, 44, 1819)
  | "6206" => some (2872, 42, 1698)
  | "6207" => some (13545, 198, 6845)
  | "6208" => some (2615, 37, 2232)
  | "6209" => some (3843, 55, 2773)
  | "6301" => some (2233, 33, 849)
  | "6303" => some (752, 11, 344)
  | "6305" => some (1471, 21, 999)
  | "6306" => some (6637, 97, 3192)
  | "6308" => some (1385, 20, 601)
  | "6309" => some (3533, 52, 1904)
  | "6402" => some (2945, 42, 2166)
  | "6403" => some (2560, 37, 1493)
  | "6404" => some (4759, 69, 2814)
  | "6405" => some (9479, 139, 4290)
  | "6406" => some (2724, 40, 1509)
  | "6407" => some (4440, 65, 2430)
  | "6408" => some (9734, 143, 4624)
  | "6409" => some (11828, 175, 4577)
  | "6410" => some (4776, 70, 2505)
  | "6411" => some (828, 12, 540)
  | "6501" => some (1425, 21, 637)
  | "6502" => some (303, 4, 148)
  | "6503" => some (1577, 24, 460)
  | "6504" => some (3468, 50, 2617)
  | "6505" => some (1953, 28, 1731)
  | "6506" => some (1858, 27, 918)
  | "6509" => some (4208, 61, 2608)
  | "6510" => some (8131, 122, 2144)
  | "6511" => some (3801, 55, 2179)
  | "6512" => some (1671, 25, 723)
  | "6601" => some (3847, 56, 1825)
  | "6602" => some (9496, 138, 5253)
  | "6603" => some (4214, 61, 2521)
  | "6604" => some (977, 14, 518)
  | "6605" => some (4658, 68, 2540)
  | "6607" => some (1894, 27, 1177)
  | "6608" => some (9039, 136, 2070)
  | "6620" => some (61661, 914, 22405)
  | "6704" => some (2110, 31, 1018)
  | "6705" => some (10963, 155, 9798)
  | "6706" => some (3467, 50, 2241)
  | "6707" => some (105889, 1459, 123547)
  | "6708" => some (118151, 1679, 98579)
  | "6709" => some (3716, 54, 2098)
  | "6801" => some (13878, 208, 3403)
  | "6802" => some (16298, 240, 6880)
  | "6803" => some (10771, 162, 2310)
  | "6804" => some (4729, 70, 2143)
  | "6809" => some (46841, 678, 29698)
  | "6901" => some (0, 0, 677)
  | "6902" => some (13733, 204, 5054)
  | "6903" => some (66646, 996, 18388)
  | "6904" => some (36023, 542, 7455)
  | "6905" => some (28610, 431, 4907)
  | "6906" => some (0, 0, 7328)
  | "6907" => some (11906, 174, 6290)
  | "6908" => some (6415, 94, 3384)
  | "6909" => some (1823, 27, 926)
  | "7100" => some (309, 5, 99)
  | "7101" => some (516, 8, 159)
  | "7103" => some (21052, 314, 6099)
  | "7104" => some (465, 7, 193)
  | "7105" => some (320, 5, 136)
  | "7106" => some (3691, 54, 2040)
  | "7107" => some (6827, 100, 3219)
  | "7108" => some (4872, 71, 2978)
  | "7109" => some (1896, 28, 825)
  | "7110" => some (7753, 114, 3190)
  | "7111" => some (7570, 114, 1679)
  | "7112" => some (9933, 144, 6182)
  | "7113" => some (7562, 111, 3776)
  | "7114" => some (10523, 153, 6411)
  | "7115" => some (9019, 131, 5479)
  | "7116" => some (10519, 155, 4431)
  | "7117" => some (15754, 231, 7391)
  | "7118" => some (24529, 362, 10042)
  | "7119" => some (31162, 462, 11516)
  | "7120" => some (106471, 1581, 36843)
  | "7121" => some (135875, 2031, 37427)
  | "7122" => some (5308, 77, 3431)
  | "7200" => some (51971, 779, 12850)
  | "7201" => some (34025, 508, 9825)
  | "7202" => some (281, 4, 122)
  | "7203" => some (1258, 18, 1020)
  | "7204" => some (0, 0, 0)
  | "7205" => some (0, 0, 0)
  | "7301" => some (9722, 141, 6092)
  | "7302" => some (14448, 210, 8825)
  | "7307" => some (5999, 87, 3394)
  | "7308" => some (4118, 59, 3087)
  | "7400" => some (59766, 895, 14778)
  | _ => none

/-- RCW 51.16.035, 51.16.140(1)-(2), 51.32.090(6), 51.32.073(1); WAC 296-17-895 & 296-17-920 (eff. 1/1/2026).
Returns (employerDue, employeeDue) in whole dollars, half up. Supplemental pension is $0.0956/hr each side (not exp-modified). -/
def wcPremiumShares2026 (hours accE4 sawE4 medE4 expE4 : Int) (employerPaysSaw : Bool) : Int × Int :=
  let h := pos hours
  let accE8 := h * pos accE4 * pos expE4
  let sawE8 := h * pos sawE4 * pos expE4
  let medE8 := h * pos medE4 * pos expE4
  let supHalfE8 := h * 956 * 10000
  let sawEeE8 := if employerPaysSaw then 0 else sawE8 / 2
  let sawErE8 := sawE8 - sawEeE8
  let medEeE8 := medE8 / 2
  let medErE8 := medE8 - medEeE8
  (divR .halfUp (accE8 + sawErE8 + medErE8 + supHalfE8) 100000000,
   divR .halfUp (sawEeE8 + medEeE8 + supHalfE8) 100000000)

-- source: official-example (published table: WAC 296-17-895 "Base Rates Effective January 1, 2026", WSR 25-24-041,
-- law/wac_296-17-895_20261211.html (app.leg.wa.gov), parsed by the build tools into
-- UsGlobal/TableAnchorsWa.lean)
-- provenance: statute (expected table parsed from the official source law/wac_296-17-895_20261211.html (WAC 296-17-895, WSR 25-24-041), sha256 f7497cc88d2496fa9c44e058f4abaf5f6cbc0874eff93423aa6b39d91fe342f0; parser the build tools)
/-- Every one of the rule's 313 risk classes gets exactly its three published base rates. (The match has no other
class; checked when the table was added.) -/
theorem wcBaseRates2026_matches_source :
    UsTableAnchors.expectedWcBaseRates2026.length = 313 ∧
    UsTableAnchors.expectedWcBaseRates2026.all (fun (c, a, b, d) => wcBaseRates2026 c == some (a, b, d)) = true := by
  decide +kernel


def waWorkersCompCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match targetObj g "waWorkersComp" with
  | none => []
  | some o =>
    let hrs := pos (TaxKernel.K.«hoursWorked».int o)
    let rc := TaxKernel.K.«riskClass».str o
    let baseOpt :=
      if TaxKernel.K.«accidentRateE4».has o then
        some (pos (TaxKernel.K.«accidentRateE4».int o), pos (TaxKernel.K.«stayAtWorkRateE4».int o), pos (TaxKernel.K.«medicalAidRateE4».int o))
      else wcBaseRates2026 rc
    match baseOpt with
    | none => []
    | some (accE4, sawE4, medE4) =>
      let expE4 := if TaxKernel.K.«experienceFactor».has o then pos (numScaled o "experienceFactor" 4) else 10000
      let empPaysSaw := TaxKernel.K.«employerPaysStayAtWork».bool o
      let (erDue, eeDue) := wcPremiumShares2026 hrs accE4 sawE4 medE4 expE4 empPaysSaw
      [flatCharge .sscEmployer "Washington workers' compensation premium (employer)" erDue (level := .state)
        (base := hrs) (bearer := .employer)
        (statute := s!"RCW 51.16.035, 51.16.140(1)-(2), 51.32.090(6), 51.32.073(1); WAC 296-17-895, 296-17-920 (eff. 1/1/2026): risk class {rc}, Accident Fund 100% + 1/2 Medical Aid + Stay at Work share + $0.0956/hr Supplemental Pension"),
       flatCharge .sscEmployee "Washington workers' compensation premium (employee)" eeDue (level := .state)
        (base := hrs)
        (statute := s!"RCW 51.16.140(1), 51.32.090(6), 51.32.073(1); WAC 296-17-895, 296-17-920 (eff. 1/1/2026): risk class {rc}, 1/2 Medical Aid + Stay at Work share + $0.0956/hr Supplemental Pension")]

def waWorkersCompFamily : Family :=
  { name := "2110 Washington state-fund workers' compensation hourly premiums (2026)",
    covers := [.sscEmployer, .sscEmployee], run := fun _ g _ => waWorkersCompCharges g }

/-- Seattle Mun. Code Ch. 5.37 (eff. Jan. 1, 2025; TY 2026): Seattle Social Housing Tax.
5% employer payroll tax on annual compensation paid in Seattle to an employee exceeding $1,000,000.
Not indexed for inflation; no small-business exemption.
Accepts `seattleSocialHousing` object (`employeeComp` or `employeeComps`), or flat company keys
(`usState`: "WA", `city`: "Seattle", `employeeComp` / `employeeComps`). -/
def seattleSocialHousingTax (comps : List Int) : Int × Int × Int :=
  let totalComp := isum (comps.map pos)
  let excess := isum (comps.map (fun x => pos (pos x - 1000000)))
  let tax := divR .down (excess * 5) 100
  (totalComp, excess, tax)

def seattleSocialHousingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let objOpt : Option Json :=
    match targetObj g "seattleSocialHousing" with
    | some o => some o
    | none =>
      if g.entity == .company && TaxKernel.K.«usState».str c == "WA" && TaxKernel.K.«city».str c == "Seattle"
         && (TaxKernel.K.«employeeComp».has c || TaxKernel.K.«employeeComps».has c) then some c
      else none
  match objOpt with
  | none => []
  | some o =>
    let comps : List Int :=
      match o.getObjVal? TaxKernel.K.«employeeComps».name with
      | .ok (.arr a) => a.toList.map (fun j => match j with | .num n => pos (numToInt n) | _ => 0)
      | _ => if TaxKernel.K.«employeeComp».has o then [pos (TaxKernel.K.«employeeComp».int o)] else []
    if comps.isEmpty then [] else
    let (totalComp, excess, tax) := seattleSocialHousingTax comps
    [charge .sscEmployer "Seattle Social Housing Tax" totalComp (fun _ => excess) (fun _ => tax)
      (level := .local) (bearer := .employer)
      (statute := "Seattle Mun. Code Ch. 5.37 (eff. Jan. 1, 2025; TY 2026): 5% on annual Seattle employee compensation exceeding $1,000,000 per employee; unindexed, no small-business exemption")]

def seattleSocialHousingFamily : Family :=
  { name := "2111 Seattle Social Housing Tax (2026)",
    covers := [.sscEmployer], run := fun _ g _ => seattleSocialHousingCharges g }

/-- Seattle Mun. Code Ch. 5.38 (RCW 35.22.280; Director's Rule 5-980): Seattle JumpStart Payroll Expense Tax.
Official source: seattle.gov/city-finance/business-taxes-and-licenses/seattle-taxes/payroll-expense-tax
and seattle.gov/city-finance/about-city-finance/directors-rules/directors-rule-5-980 (fetched 2026-12-04).
- Subject-to-tax gate (SMC 5.38.040.A.1, prior calendar year Seattle payroll expense):
  * TY 2025: prior-year (2024) Seattle payroll >= $8,837,302 and >= 1 employee with comp >= $189,371.
  * TY 2026: prior-year (2025) Seattle payroll >= $9,074,409 and >= 1 employee with comp >= $194,452.
- Business tier (current calendar year Seattle payroll expense, SMC 5.38.030; Rule 5-980 Ex. 19):
  * TY 2025: Tier 1 < $126,247,176 | Tier 2 [$126,247,176, $1,262,471,758) | Tier 3 >= $1,262,471,758.
  * TY 2026: Tier 1 < $129,634,413 | Tier 2 [$129,634,413, $1,296,344,132) | Tier 3 >= $1,296,344,132.
- Rates on ENTIRE annual Seattle compensation of each employee meeting threshold (Rule 5-980(4)(a), Ex. 17-19):
  * Mid tier (2025: [$189,371, $504,989); 2026: [$194,452, $518,538)): 0.746% / 0.746% / 1.492%.
  * High tier (2025: >= $504,989; 2026: >= $518,538): 1.811% / 2.024% / 2.557%.
- Conditions: prior-year payroll gate (modelled); current-year business tier (modelled, defaults to max of
  priorYearSeattlePayroll and summed employee comps if currentYearSeattlePayroll omitted); statutory entity
  exemptions under SMC 5.38.040.B (grocery, government, etc.: input flag `isExempt`); nonprofit healthcare
  partial exemption (SMC 5.38.040.B.4: not separately modelled unless `isExempt` set).
- Accepts `seattleJumpStart` / `seattlePayrollExpense` nested object or flat company keys (`usState`: "WA",
  `city`: "Seattle", `priorYearSeattlePayroll`, `employeeCompensation` / `employeeComp` / `employeeComps`). -/
def seattleJumpStartTax (year : Int) (priorPayroll currentPayroll : Int) (comps : List Int)
    (isExempt : Bool := false) : Int × Int × Int :=
  let (minPrior, tier1Max, tier2Max, empMin, empHigh) :=
    if year == 2025 then (8837302, 126247176, 1262471758, 189371, 504989)
    else (9074409, 129634413, 1296344132, 194452, 518538)
  let totalComp := isum (comps.map pos)
  if isExempt || priorPayroll < minPrior then
    (totalComp, 0, 0)
  else
    let bizPayroll := if currentPayroll > 0 then currentPayroll else max priorPayroll totalComp
    let (midRate, highRate) : Int × Int :=
      if bizPayroll < tier1Max then (746, 1811)
      else if bizPayroll < tier2Max then (746, 2024)
      else (1492, 2557)
    let (taxableBase, taxNum) := comps.foldl (fun (accBase, accNum) rawC =>
      let c := pos rawC
      if c >= empHigh then (accBase + c, accNum + c * highRate)
      else if c >= empMin then (accBase + c, accNum + c * midRate)
      else (accBase, accNum)) (0, 0)
    (totalComp, taxableBase, divR .halfUp taxNum 100000)

def seattleJumpStartCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let objOpt : Option Json :=
    match targetObj g "seattleJumpStart" with
    | some o => some o
    | none =>
      match targetObj g "seattlePayrollExpense" with
      | some o => some o
      | none =>
        if g.entity == .company && TaxKernel.K.«usState».str c == "WA" && TaxKernel.K.«city».str c == "Seattle"
           && TaxKernel.K.«priorYearSeattlePayroll».has c
           && (TaxKernel.K.«employeeCompensation».has c || TaxKernel.K.«employeeComp».has c || TaxKernel.K.«employeeComps».has c) then some c
        else none
  match objOpt with
  | none => []
  | some o =>
    let priorPayroll := pos (TaxKernel.K.«priorYearSeattlePayroll».int o)
    let currPayroll :=
      if TaxKernel.K.«currentYearSeattlePayroll».has o then pos (TaxKernel.K.«currentYearSeattlePayroll».int o)
      else if TaxKernel.K.«seattlePayroll».has o then pos (TaxKernel.K.«seattlePayroll».int o)
      else 0
    let isExempt := TaxKernel.K.«isExempt».bool o || TaxKernel.K.«exemptGrocery».bool o
    let comps : List Int :=
      match o.getObjVal? TaxKernel.K.«employeeComps».name with
      | .ok (.arr a) => a.toList.map (fun j => match j with | .num n => pos (numToInt n) | _ => 0)
      | _ =>
        if TaxKernel.K.«employeeCompensation».has o then [pos (TaxKernel.K.«employeeCompensation».int o)]
        else if TaxKernel.K.«employeeComp».has o then [pos (TaxKernel.K.«employeeComp».int o)]
        else []
    if comps.isEmpty then [] else
    let (totalComp, taxableBase, tax) := seattleJumpStartTax g.year priorPayroll currPayroll comps isExempt
    [charge .sscEmployer "Seattle JumpStart payroll expense tax" totalComp (fun _ => taxableBase) (fun _ => tax)
      (level := .local) (bearer := .employer)
      (statute := s!"SMC ch. 5.38 (SMC 5.38.030, 5.38.040; RCW 35.22.280; Director's Rule 5-980; TY {g.year}): Seattle payroll expense tax on full annual Seattle compensation of employees at or above statutory threshold for businesses meeting prior-year payroll gate")]

def seattleJumpStartFamily : Family :=
  { name := "2112 Seattle JumpStart payroll expense tax (2025-2026)",
    covers := [.sscEmployer], run := fun _ g _ => seattleJumpStartCharges g }




/-- Round up to the nearest $1,000 per RCW 84.36.385(8) ("The adjusted thresholds must be rounded up to
the nearest one thousand dollars"). -/
def ceilTo1000 (x : Int) : Int :=
  if x <= 0 then 0 else ((x + 999) / 1000) * 1000

/-- Income thresholds 1, 2, 3 for taxes levied for collection in 2024–2026 under
RCW 84.36.383(7)-(9) (renumbered (8)-(10)) and RCW 84.36.385(8), as amended by Laws 2023 c. 147 s. 2-3
(eff. taxes levied for collection in 2024–2026; Laws 2026 c. 163 s. 102, 402 raises percentages to
60%/70%/80% only for taxes levied for collection in 2027 and thereafter):
- Threshold 1: greater of $30,000 (or prior threshold) or 50% of county median household income, rounded up to $1,000
- Threshold 2: greater of $35,000 (or prior threshold) or 60% of county median household income, rounded up to $1,000
- Threshold 3: greater of $40,000 (or prior threshold) or 70% of county median household income, rounded up to $1,000. -/
def waSeniorThresholds2025_2026 (countyMhi t1Override t2Override t3Override : Int) : Int × Int × Int :=
  let t1Base := if countyMhi > 0 then max 30000 (ceilTo1000 (divR .halfUp (countyMhi * 50) 100)) else 30000
  let t2Base := if countyMhi > 0 then max 35000 (ceilTo1000 (divR .halfUp (countyMhi * 60) 100)) else 35000
  let t3Base := if countyMhi > 0 then max 40000 (ceilTo1000 (divR .halfUp (countyMhi * 70) 100)) else 40000
  let t1 := if t1Override > 0 then t1Override else t1Base
  let t2 := if t2Override > 0 then t2Override else t2Base
  let t3 := if t3Override > 0 then t3Override else t3Base
  (t1, t2, t3)

/-- Core pure calculation for WA Senior, Disabled, and Veteran Primary-Residence Property Tax Exemption
and Valuation Freeze for taxes levied for collection in 2025 and 2026:
- RCW 84.36.381(1)-(3), (5)-(6) as amended by Laws 2023 c. 147 s. 1 (SHB 1355.SL, eff. taxes levied for
  collection in 2024–2026; Laws 2025 c. 200 s. 1, 3 lowering veteran rating to 40% and Laws 2026 c. 163
  s. 101, 402 raising regular-levy exemptions to $70k/45% up to $200k and $80k/80% apply only to taxes
  levied for collection in 2027 and thereafter).
- Sources (verified official copies):
  * https://app.leg.wa.gov/RCW/default.aspx?cite=84.36.381 (RCW 84.36.381)
  * https://app.leg.wa.gov/RCW/default.aspx?cite=84.36.383 (RCW 84.36.383)
  * https://app.leg.wa.gov/RCW/default.aspx?cite=84.36.385 (RCW 84.36.385)
  * https://app.leg.wa.gov/RCW/default.aspx?cite=84.52.065 (RCW 84.52.065)
  * https://lawfilesext.leg.wa.gov/biennium/2023-24/Pdf/Bills/Session%20Laws/House/1355-S.SL.pdf (Laws 2023 c. 147)
- Eligibility conditions:
  1. Owned and occupied as principal place of residence (>6 months/yr, RCW 84.36.381(1)-(2), 84.36.383(10)): input flags (default true when key is provided).
  2. Status (RCW 84.36.381(3)): age >= 61, OR retired from regular gainful employment by reason of disability,
     OR veteran receiving VA compensation at >= 80% combined service-connected rating or total disability rating
     (2024–2026; 40% is 2027+), OR surviving spouse/domestic partner >= 57 of a person receiving the exemption at death.
  3. Combined disposable income <= income threshold 3 (RCW 84.36.381(5)(a)).
- Returns `(qualifies, tier, frozenVal, regularTaxableVal)` where `tier` is 1, 2, 3, or 0 (non-qualifying). -/
def waSeniorExemptionEval
    (ownedPrincipal : Bool) (age : Int) (retiredDisability : Bool)
    (vetDisabilityPct : Int) (vetTotalDisability : Bool) (survivingSpouse : Bool)
    (cdi t1 t2 t3 assessedVal frozenAssessedVal subsequentImpr : Int)
    : Bool × Nat × Int × Int :=
  let av := pos assessedVal
  let statusOk :=
    age >= 61 ||
    retiredDisability ||
    vetDisabilityPct >= 80 ||
    vetTotalDisability ||
    (survivingSpouse && age >= 57)
  if !ownedPrincipal || !statusOk || cdi > t3 then
    (false, 0, av, av)
  else
    -- RCW 84.36.381(6)(a)-(c): valuation freeze capped at current true & fair value plus subsequent improvements
    let baseFrozen := if frozenAssessedVal > 0 then min av frozenAssessedVal else av
    let frozenVal := baseFrozen + pos subsequentImpr
    -- RCW 84.36.381(5)(b)(i)-(ii) (2023 c. 147 s. 1, eff. 2024–2026)
    if cdi <= t1 then
      let regExempt := max 60000 (divR .halfUp (frozenVal * 60) 100)
      (true, 1, frozenVal, pos (frozenVal - regExempt))
    else if cdi <= t2 then
      let regExempt := min 70000 (max 50000 (divR .halfUp (frozenVal * 35) 100))
      (true, 2, frozenVal, pos (frozenVal - regExempt))
    else
      (true, 3, frozenVal, frozenVal)

def waSeniorPropertyExemptionCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  match targetObj g "waSeniorPropertyExemption" with
  | none => []
  | some o =>
    let av := pos (TaxKernel.K.«assessedValue».int o)
    if av <= 0 then [] else
    let county := if TaxKernel.K.«county».str o != "" then TaxKernel.K.«county».str o else "Washington"
    let owned := if TaxKernel.K.«ownedAndOccupied».has o then TaxKernel.K.«ownedAndOccupied».bool o else true
    let principal := if TaxKernel.K.«principalResidence».has o then TaxKernel.K.«principalResidence».bool o else true
    let age := TaxKernel.K.«age».int o
    let retiredDis := TaxKernel.K.«retiredDisability».bool o
    let vetPct := pos (TaxKernel.K.«veteranDisabilityPct».int o)
    let vetTotal := TaxKernel.K.«veteranTotalDisability».bool o
    let survSpouse := TaxKernel.K.«survivingSpouse».bool o
    let cdi :=
      if TaxKernel.K.«combinedDisposableIncome».has o then pos (TaxKernel.K.«combinedDisposableIncome».int o)
      else pos (TaxKernel.K.«householdIncome».int o - pos (TaxKernel.K.«medicalDeductions».int o))
    let (t1, t2, t3) := waSeniorThresholds2025_2026
      (pos (TaxKernel.K.«countyMedianIncome».int o))
      (pos (TaxKernel.K.«incomeThreshold1».int o))
      (pos (TaxKernel.K.«incomeThreshold2».int o))
      (pos (TaxKernel.K.«incomeThreshold3».int o))
    let frozenIn := pos (TaxKernel.K.«frozenAssessedValue».int o)
    let impr := pos (TaxKernel.K.«subsequentImprovements».int o)
    let (qualifies, tier, frozenVal, regTaxable) :=
      waSeniorExemptionEval (owned && principal) age retiredDis vetPct vetTotal survSpouse
        cdi t1 t2 t3 av frozenIn impr
    let rateE5 (kE5 kF : String) : Int :=
      if has o kE5 then pos (intField o kE5)
      else if has o kF then pos (numScaled o kF 5)
      else 0
    let regRateE5 := rateE5 "regularLevyRatePer1000E5" "regularLevyRatePer1000"
    let excRateE5 := rateE5 "excessLevyRatePer1000E5" "excessLevyRatePer1000"
    let lidRateE5 := rateE5 "lidLiftExemptRatePer1000E5" "lidLiftExemptRatePer1000"
    let p1Raw := rateE5 "stateSchoolPart1RatePer1000E5" "stateSchoolPart1RatePer1000"
    let p2Raw := rateE5 "stateSchoolPart2RatePer1000E5" "stateSchoolPart2RatePer1000"
    let p1E5 := min p1Raw 360000
    let p2E5 := min p2Raw (pos (360000 - p1E5))
    let indE4 := if TaxKernel.K.«indicatedRatio».has o then pos (numScaled o "indicatedRatio" 4) else 10000
    let eqVal (v : Int) : Int :=
      if indE4 > 0 && indE4 != 10000 then divR .halfUp (v * 10000) indE4 else v
    let tierNote :=
      if qualifies then s!"qualifying Tier {tier} (frozen valuation ${frozenVal}, regular taxable ${regTaxable}; exempt from excess levies, RCW 84.52.065(2) Part 2, and exempt RCW 84.55.050 lid lifts)"
      else s!"non-qualifying (full assessed valuation ${av}, all levies apply)"
    let cReg := if regRateE5 > 0 then
        [charge .propertyRecurrent s!"Washington senior residence regular property levy ({county} County)" av
          (fun _ => regTaxable) (fun b => divR .halfUp (b * regRateE5) 100000000) (level := .local)
          (statute := s!"RCW 84.36.381(5)(b), (6) (Laws 2023 c. 147 s. 1, TY {g.year}): {tierNote}")]
      else []
    let cExc := if excRateE5 > 0 && !qualifies then
        [charge .propertyRecurrent s!"Washington senior residence excess property levy ({county} County)" av
          id (fun b => divR .halfUp (b * excRateE5) 100000000) (level := .local)
          (statute := s!"RCW 84.36.381(5)(a), RCW 84.52.052 (TY {g.year}): excess property levy (exempt if qualifying)")]
      else []
    let cLid := if lidRateE5 > 0 && !qualifies then
        [charge .propertyRecurrent s!"Washington senior residence lid-lift property levy ({county} County)" av
          id (fun b => divR .halfUp (b * lidRateE5) 100000000) (level := .local)
          (statute := s!"RCW 84.36.381(5)(a), RCW 84.55.050 (TY {g.year}): designated exempt regular levy lid lift (exempt if qualifying)")]
      else []
    let cP1 := if p1E5 > 0 then
        [charge .propertyRecurrent "Washington senior residence state common school property levy (Part 1)" (eqVal av)
          (fun _ => eqVal regTaxable) (fun b => divR .halfUp (b * p1E5) 100000000) (level := .state)
          (statute := s!"RCW 84.52.065(1), RCW 84.36.381(5)(b), (6) (TY {g.year}): State common school levy Part 1 on regular taxable value ({tierNote})")]
      else []
    let cP2 := if p2E5 > 0 && !qualifies then
        [charge .propertyRecurrent "Washington senior residence state common school property levy (Part 2)" (eqVal av)
          id (fun b => divR .halfUp (b * p2E5) 100000000) (level := .state)
          (statute := s!"RCW 84.52.065(2), RCW 84.36.381(5)(a) (TY {g.year}): State common school levy Part 2 (exempt if qualifying)")]
      else []
    cReg ++ cExc ++ cLid ++ cP1 ++ cP2

def waSeniorPropertyExemptionFamily : Family :=
  { name := "4106 Washington senior/disabled/veteran residence property exemption and freeze (2025-2026)",
    covers := [.propertyRecurrent], run := fun _ g _ => waSeniorPropertyExemptionCharges g }

/-! ## Small business B&O tax credit (RCW 82.04.4451, 2025-2026)

Official text: RCW 82.04.4451(1)-(3) (eff. until Jan 1, 2029; 2026 c 250 s 7; 2022 c 295 s 1,
https://app.leg.wa.gov/RCW/default.aspx?cite=82.04.4451):
- (1): "Except for taxpayers that report at least 50 percent of their taxable amount under RCW 82.04.255,
  82.04.290(2)(a), 82.04.285, and 82.04.405, the maximum credit for a taxpayer for a reporting period is $55
  multiplied by the number of months in the reporting period... For a taxpayer that reports at least 50 percent
  of its taxable amount under RCW 82.04.255, 82.04.290(2)(a), 82.04.285, and 82.04.405, the maximum credit for
  a taxpayer for a reporting period is $160 multiplied by the number of months in the reporting period"
- (2): "When the amount of tax otherwise due under this chapter is equal to or less than the maximum credit,
  a credit is allowed equal to the amount of tax otherwise due under this chapter."
- (3): "When the amount of tax otherwise due under this chapter exceeds the maximum credit, a reduced credit is
  allowed equal to twice the maximum credit, minus the tax otherwise due under this chapter, but not less than zero."

Classification rates for the 50%-test provisions:
- RCW 82.04.255 (real estate brokers): 1.5% (1500/100000).
- RCW 82.04.290(2)(a) (service and other activities): 1.5% (<$1M prior-year), 1.75% ($1M-<$5M), 2.1% (>=$5M from Oct 1, 2025).
- RCW 82.04.285(1)-(2) (contests of chance): 1.5% plus 0.26% problem gambling surcharge when >=$50,000/yr (eff. until Jan 1, 2027).
- RCW 82.04.405(1): gross income of credit unions exempt ("this chapter shall not apply"); the (2)(a) 1.2% merger case is not modelled.
-/

def waBoServiceRateForYear (year : Nat) (prior group : Int) (fromOct2025 : Bool) : Int :=
  if prior < 1000000 && group < 1000000 then 1500
  else if year == 2025 && !fromOct2025 then 1750
  else serviceRate prior group

def waBoSbcEval (grossTax svcCatTaxable totalTaxable months : Int) : Int × Int × Int :=
  let m := if months > 0 then months else 12
  let isSvc50 := totalTaxable > 0 && svcCatTaxable * 2 >= totalTaxable
  let maxCredit := (if isSvc50 then 160 else 55) * m
  let credit :=
    if grossTax <= maxCredit then grossTax
    else pos (2 * maxCredit - grossTax)
  (maxCredit, credit, pos (grossTax - credit))

def waBoPeriodMonths (o : Json) : Int :=
  let m := TaxKernel.K.«reportingPeriodMonths».int o
  if m > 0 then m
  else
    let p := TaxKernel.K.«reportingPeriod».str o
    if p == "monthly" then 1
    else if p == "quarterly" then 3
    else 12

def waBoComputeWithSbc (year : Nat) (o : Json) : List Charge :=
  let retail := pos (TaxKernel.K.«retailing».int o)
  let wholesale := pos (TaxKernel.K.«wholesaling».int o)
  let mfg := pos (TaxKernel.K.«manufacturing».int o)
  let extract := pos (TaxKernel.K.«extracting».int o)
  let intlInv := pos (TaxKernel.K.«intlInvestmentMgmt».int o)
  let svc := pos (if TaxKernel.K.«services».has o then TaxKernel.K.«services».int o else TaxKernel.K.«serviceGrossReceipts».int o)
  let reBrokers := pos (TaxKernel.K.«realEstateBrokers».int o)
  let gambling := pos (TaxKernel.K.«contestsOfChance».int o)
  -- RCW 82.04.405(1): "this chapter shall not apply to the gross income of credit unions"; the (2)(a) 1.2 percent case
  -- (from 1 Oct 2025, a credit union that "merges or acquires a bank") is not modelled, so `creditUnions` is not taxed.
  let totalTaxable := retail + wholesale + mfg + extract + intlInv + svc + reBrokers + gambling
  if totalTaxable <= 0 then [] else
  let prior := pos (TaxKernel.K.«priorYearServiceGross».int o)
  let group := if TaxKernel.K.«affiliatedPriorYearServiceGross».has o then pos (TaxKernel.K.«affiliatedPriorYearServiceGross».int o) else prior
  let fromOct2025 := if TaxKernel.K.«fromOct2025».has o then TaxKernel.K.«fromOct2025».bool o else true
  let svcRate := waBoServiceRateForYear year prior group fromOct2025
  let gamblingRate := if gambling >= 50000 then 1760 else 1500
  let grossTax :=
    divR .halfUp (retail * 471) 100000
    + divR .halfUp ((wholesale + mfg + extract) * 484) 100000
    + divR .halfUp (intlInv * 275) 100000
    + divR .halfUp (svc * svcRate) 100000
    + divR .halfUp (reBrokers * 1500) 100000
    + divR .halfUp (gambling * gamblingRate) 100000
  let svcCatTaxable := svc + reBrokers + gambling
  let months := waBoPeriodMonths o
  let (maxCred, cred, _) := waBoSbcEval grossTax svcCatTaxable totalTaxable months
  [charge .other "Washington B&O tax (small business credit)" totalTaxable id (fun _ => grossTax)
    (credit := cred) (level := .state)
    (statute := s!"RCW 82.04.4451(1)-(3) (2026 c 250 s 7; 2022 c 295 s 1, TY {year}); RCW 82.04.405(1) credit unions exempt: gross B&O ${grossTax}, {months}-month max credit ${maxCred}, credit ${cred}")]

def waBoSmallBusinessCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  match targetObj g "waBoSmallBusiness" with
  | some o => waBoComputeWithSbc g.year o
  | none =>
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    let h := g.household.raw
    if g.entity == .company && TaxKernel.K.«waBo».has c then
      let o := c.getObjValD TaxKernel.K.«waBo».name
      if TaxKernel.K.«applySmallBusinessCredit».bool o || TaxKernel.K.«reportingPeriodMonths».has o || TaxKernel.K.«reportingPeriod».has o then
        waBoComputeWithSbc g.year o
      else []
    else
      let isWa := TaxKernel.K.«usState».str g.raw == "WA" || TaxKernel.K.«usState».str h == "WA" || TaxKernel.K.«usState».str c == "WA"
      if !isWa then []
      else if TaxKernel.K.«serviceGrossReceipts».has g.raw then waBoComputeWithSbc g.year g.raw
      else if TaxKernel.K.«serviceGrossReceipts».has h then waBoComputeWithSbc g.year h
      else if TaxKernel.K.«serviceGrossReceipts».has c then waBoComputeWithSbc g.year c
      else []

def waBoSmallBusinessFamily : Family :=
  { name := "6001 Washington B&O tax with small business credit (RCW 82.04.4451, 2025-2026)",
    covers := [.other], run := fun _ g _ => waBoSmallBusinessCharges g }

/-! ## Luxury motor vehicle excise tax on sales and leases (RCW 82.08.817; Laws 2026 ch. 255 s. 201)

Official text: RCW 82.08.817(1)-(6) (2026 c 255 s 201; 2025 c 417 s 203, held copy
`exchange/law/US/wa_mvt_luxury_law.body`):
- (1)(a)-(b): "an additional tax of eight percent" on (i) "the portion of the selling price plus trade-in
  property of like kind for purchased vehicles in excess of the deduction amount" or (ii) "In the case of a
  lease requiring periodic payments, is the value of the motor vehicle in excess of the deduction amount
  specified in subsection (2) of this section, at the inception of the lease, multiplied by eight percent."
- (2): "The deduction amount is $100,000 for fiscal year 2026. The deduction amount must be annually adjusted
  on July 1st of each year by increasing the amount by two percent and rounding the result to the nearest
  whole dollar." -> $100,000 Jan 1-Jun 30, 2026; $102,000 Jul 1-Dec 31, 2026.
- (3)(a)-(b): Lease tax may be collected proportionally over scheduled lease payments; unpaid balance due on early termination.
- (4)(a): Exempts (i) commercial motor vehicle (RCW 46.25.010), (ii) GVWR > 10,000 lb other than motor homes
  (RCW 46.04.305), (iii) "From July 1, 2026, through December 31, 2026, a motor home, as defined in RCW 46.04.305."
- (4)(b), (6)(b): Exempts RCW 82.08.0317/0264 sales, farm vehicles (except cannabis production), off-road,
  nonhighway vehicles, and snowmobiles.
- (6)(c): '"Value of the motor vehicle" means the fair market value of the motor vehicle plus the value of
  trade-in property of like kind.'
-/

def waMotorLuxuryDeduction2026 (saleDate : String) : Int :=
  if decide (saleDate >= "2026-07-01") then 102000 else 100000

def waMotorLuxuryEval (saleDate : String) (priceOrFmv tradeIn : Int)
    (isCommercial : Bool) (gvwrPounds : Int) (isMotorHome : Bool)
    (isFarm cannabisUse isOffRoad isNonhighway isSnowmobile statutoryExempt : Bool) : Int × Int × Int :=
  let ded := waMotorLuxuryDeduction2026 saleDate
  let totalVal := pos priceOrFmv + pos tradeIn
  let exempt :=
    isCommercial
    || (gvwrPounds > 10000 && !isMotorHome)
    || (isMotorHome && decide (saleDate >= "2026-07-01"))
    || (isFarm && !cannabisUse)
    || isOffRoad || isNonhighway || isSnowmobile || statutoryExempt
  if exempt then (totalVal, 0, 0)
  else
    let excess := pos (totalVal - ded)
    let tax := divR .halfUp (excess * 800) BP
    (totalVal, excess, tax)

def waMotorLuxuryCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let h := g.household.raw
  let optO : Option Json :=
    match targetObj g "waMotorLuxury" with
    | some o => some o
    | none =>
      let isWa :=
        TaxKernel.K.«salesTaxState».str g.raw == "WA" || TaxKernel.K.«usState».str g.raw == "WA"
        || TaxKernel.K.«salesTaxState».str h == "WA" || TaxKernel.K.«usState».str h == "WA"
        || TaxKernel.K.«salesTaxState».str c == "WA" || TaxKernel.K.«usState».str c == "WA"
      if !isWa then none
      else if TaxKernel.K.«motorVehicleLeaseValue».has g.raw then some g.raw
      else if TaxKernel.K.«motorVehicleLeaseValue».has h then some h
      else if TaxKernel.K.«motorVehicleLeaseValue».has c then some c
      else none
  match optO with
  | none => []
  | some o =>
    let saleDate :=
      let d1 := TaxKernel.K.«saleDate».str o
      if d1 != "" then d1
      else let d2 := TaxKernel.K.«date».str o
      if d2 != "" then d2
      else let d3 := TaxKernel.K.«date».str g.raw
      if d3 != "" then d3 else "2026-01-01"
    let basePrice :=
      if TaxKernel.K.«motorVehicleLeaseValue».has o then pos (TaxKernel.K.«motorVehicleLeaseValue».int o)
      else if TaxKernel.K.«fairMarketValue».has o then pos (TaxKernel.K.«fairMarketValue».int o)
      else if TaxKernel.K.«sellingPrice».has o then pos (TaxKernel.K.«sellingPrice».int o)
      else pos (TaxKernel.K.«price».int o)
    let tradeIn := pos (TaxKernel.K.«tradeInValue».int o)
    let isLease := TaxKernel.K.«isLease».bool o || TaxKernel.K.«motorVehicleLeaseValue».has o
    let isCommercial := TaxKernel.K.«isCommercial».bool o || TaxKernel.K.«commercialMotorVehicle».bool o
    let gvwr := pos (TaxKernel.K.«gvwrPounds».int o)
    let isMotorHome := TaxKernel.K.«isMotorHome».bool o || TaxKernel.K.«vehicleKind».str o == "motorHome"
    let isFarm := TaxKernel.K.«isFarmVehicle».bool o
    let cannabis := TaxKernel.K.«cannabisUse».bool o
    let isOffRoad := TaxKernel.K.«isOffRoad».bool o
    let isNonhighway := TaxKernel.K.«isNonhighway».bool o
    let isSnowmobile := TaxKernel.K.«isSnowmobile».bool o
    let statEx := TaxKernel.K.«statutoryExempt».bool o
    let (totalVal, excess, fullTax) :=
      waMotorLuxuryEval saleDate basePrice tradeIn isCommercial gvwr isMotorHome
        isFarm cannabis isOffRoad isNonhighway isSnowmobile statEx
    let leasePayments := pos (TaxKernel.K.«leasePayments».int o)
    let perPayment := TaxKernel.K.«perPayment».bool o
    let dueTax :=
      if isLease && leasePayments > 0 && perPayment then divR .halfUp fullTax leasePayments
      else fullTax
    let ded := waMotorLuxuryDeduction2026 saleDate
    let mode := if isLease then "lease" else "purchase"
    [charge .salesTax "Washington luxury motor vehicle tax" totalVal (fun _ => excess) (fun _ => dueTax)
      (level := .state)
      (statute := s!"RCW 82.08.817(1)-(4), (6) (2026 c 255 s 201; 2025 c 417 s 203, date {saleDate}): 8.0% {mode} luxury motor vehicle tax above ${ded} deduction")]

def waMotorLuxuryFamily : Family :=
  { name := "5113 Washington luxury motor vehicle tax (RCW 82.08.817, sales/leases/exemptions, 2026)",
    covers := [.salesTax], run := fun _ g _ => waMotorLuxuryCharges g }

def families : List Family := [family, boFamily, waBoSmallBusinessFamily, premiumFamily, waPropertyFamily, waSeniorPropertyExemptionFamily, waMotorLuxuryFamily, waUiFamily, waWorkersCompFamily, seattleSocialHousingFamily, seattleJumpStartFamily]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard seattleSocialHousingTax [1200000] == (1200000, 200000, 10000)
#guard seattleSocialHousingTax [1000000] == (1000000, 0, 0)
#guard seattleSocialHousingTax [1500000, 900000] == (2400000, 500000, 25000)
-- 2026 WA property, UI, and workers' compensation hand-verified statutory checks
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uiCombinedRateE6 12 60 false == 17840
#guard uiCombinedRateE6 40 120 false == 60000
#guard uiCombinedRateE6 40 120 true == 54000
#guard divR .halfUp (min 70000 uiWageBase2026 * uiCombinedRateE6 12 60 false) 1000000 == 1249
#guard wcBaseRates2026 "5301" == some (336, 5, 174)
#guard wcPremiumShares2026 2000 336 5 174 10000 false == (276, 209)


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard serviceRate 6000000 6000000 == 2100
#guard serviceRate 500000 500000 == 1500
#guard serviceRate 2000000 2000000 == 1750
#guard pfmlShares 2025 100000 92 4822 == (658, 262)

-- hand figures from the statute
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOn 322000 == 22540
#guard taxOn 1200000 == 89800
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int))]) 278000).relieved == 522000
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (-50000 : Int))]) 278000).gross == 0
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int)), ("charitableDonations", toJson (389000 : Int))]) 278000).relieved == 411000


-- 2025-2026 WA senior/disabled/veteran residence property tax exemption & freeze checks (RCW 84.36.381, 2023 c. 147)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard waSeniorThresholds2025_2026 120000 0 0 0 == (60000, 72000, 84000)
#guard waSeniorThresholds2025_2026 121500 0 0 0 == (61000, 73000, 86000)
#guard waSeniorExemptionEval true 68 false 0 false false 55000 60000 72000 84000 650000 0 0 == (true, 1, 650000, 260000)
#guard waSeniorExemptionEval true 68 false 0 false false 68000 60000 72000 84000 650000 550000 50000 == (true, 2, 600000, 530000)
#guard waSeniorExemptionEval true 50 false 80 false false 80000 60000 72000 84000 650000 500000 0 == (true, 3, 500000, 500000)
#guard waSeniorExemptionEval true 68 false 0 false false 90000 60000 72000 84000 650000 500000 0 == (false, 0, 650000, 650000)
#guard waSeniorExemptionEval true 55 false 70 false false 40000 60000 72000 84000 650000 0 0 == (false, 0, 650000, 650000)

-- 2025-2026 Seattle JumpStart payroll expense tax checks (SMC ch. 5.38; Director's Rule 5-980)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard seattleJumpStartTax 2025 15000000 0 [250000] == (250000, 250000, 1865)
#guard seattleJumpStartTax 2026 15000000 0 [250000] == (250000, 250000, 1865)
#guard seattleJumpStartTax 2026 15000000 0 [192000] == (192000, 0, 0)
#guard seattleJumpStartTax 2026 150000000 0 [600000] == (600000, 600000, 12144)
#guard seattleJumpStartTax 2026 1500000000 0 [150000, 300000, 600000] == (1050000, 900000, 19818)
#guard seattleJumpStartTax 2026 8000000 0 [250000] == (250000, 0, 0)


-- 2025-2026 WA small business B&O credit checks (RCW 82.04.4451(1)-(3), 2026 c 250 s 7)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard waBoSbcEval 1800 120000 120000 12 == (1920, 1800, 0)
#guard waBoSbcEval 2400 160000 160000 12 == (1920, 1440, 960)
#guard waBoSbcEval 4500 300000 300000 12 == (1920, 0, 4500)
#guard waBoSbcEval 942 0 200000 12 == (660, 378, 564)
#guard waBoSbcEval 471 0 100000 12 == (660, 471, 0)
#guard waBoSbcEval 200 15000 15000 1 == (160, 120, 80)

-- 2026 WA luxury motor vehicle tax checks (RCW 82.08.817(1)-(4), (6); 2026 c 255 s 201)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard waMotorLuxuryEval "2026-03-01" 130000 0 false 4500 false false false false false false false == (130000, 30000, 2400)
#guard waMotorLuxuryEval "2026-08-01" 130000 0 false 4500 false false false false false false false == (130000, 28000, 2240)
#guard waMotorLuxuryEval "2026-03-01" 90000 35000 false 4500 false false false false false false false == (125000, 25000, 2000)
#guard waMotorLuxuryEval "2026-03-01" 150000 0 true 8000 false false false false false false false == (150000, 0, 0)
#guard waMotorLuxuryEval "2026-03-01" 150000 0 false 14000 false false false false false false false == (150000, 0, 0)
#guard waMotorLuxuryEval "2026-03-01" 150000 0 false 18000 true false false false false false false == (150000, 50000, 4000)
#guard waMotorLuxuryEval "2026-08-01" 150000 0 false 18000 true false false false false false false == (150000, 0, 0)

end UsGlobal.WashingtonTaxes
