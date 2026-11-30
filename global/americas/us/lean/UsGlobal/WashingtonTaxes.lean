import UsGlobal.Pit

/-!
# Washington capital gains excise tax: the whole RCW 82.87 computation on stated amounts (usb3, 30 Nov 2026)

Official text: RCW chapter 82.87 as in force (app.leg.wa.gov/rcw/default.aspx?cite=82.87&full=true, copy
incl. 2025 c 409 and 2026 c 191); DOR capital gains page (read 2026-11-30):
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
  let ex := o.getObjValD "exemptGains"
  -- RCW 82.87.050: "This chapter does not apply to the sale or exchange of" the listed assets: gains and losses
  -- of those sales are taken out of the netted long-term gain.
  let gains := intField o "longTermGain" - exemptKeys.foldl (fun s k => s + intField ex k) 0
  -- RCW 82.87.060(1): $250,000 indexed per individual; spouses or domestic partners: combined, joint or separate.
  let std := if has o "standardDeductionClaimed" then min stdLeft (pos (intField o "standardDeductionClaimed")) else stdLeft
  -- RCW 82.87.070(1): adjusted capital gain from the sale of a qualified family-owned small business.
  let fam := if boolField o "familyBusinessQualified" then pos (intField o "familyBusinessGain") else 0
  -- RCW 82.87.080(1)-(3): donations above the floor, up to the cap, no carry forward or back.
  let char := min (charityCap year) (pos (intField o "charitableDonations" - charityFloor year))
  -- RCW 82.87.040(3): gains below zero: no tax due and no carryover.
  let relieved := if gains ≤ 0 then 0 else pos (gains - std - fam - char)
  let gross := taxOn relieved
  -- RCW 82.87.100(2)(a): lesser of the tax under this chapter derived from the assets taxed elsewhere (here: the
  -- tax in proportion of those gains to the Washington capital gains) and the tax paid there; nonrefundable, no carry.
  let og := min (pos (intField o "otherStateGain")) (pos gains)
  let derived := if gains ≤ 0 then 0 else divR .halfUp (gross * og) gains
  let c1 := min derived (pos (intField o "otherStateTaxPaid"))
  -- RCW 82.87.160(1)-(2): from tax year 2025, equal to the B&O tax on the same sale, not above the tax, nonrefundable.
  let c2 := min (pos (intField o "boTaxOnSale")) (pos (gross - c1))
  { gains, relieved, gross, credit := c1 + c2, stdUsed := if gains ≤ 0 then 0 else min std gains }

def input (g : CanonGlobal) : Option Json :=
  if has g.household.raw "waCapitalGains" then some (g.household.raw.getObjValD "waCapitalGains")
  else if has g.raw "waCapitalGains" then some (g.raw.getObjValD "waCapitalGains") else none

def statute : String :=
  "RCW 82.87.040(1)(a)-(b), (3), .050(1)-(9), .060(1), (3), (4), .070, .080, .100(2), .150, .160 (2025 c 409; 2026 c 191); DOR standard deduction and charitable amounts 2025 $278,000 / $111,000, 2026 $290,000 / $116,000 (indexed)"

def charges (g : CanonGlobal) : List Charge :=
  match input g with
  | none => []
  | some o =>
    if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
    let rets := if has o "returns" then arr (o.getObjValD "returns") else [o]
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
  let c := g.raw.getObjValD "company"
  if g.entity != .company || !has c "waBo" || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD "waBo"
  let cls := ["retailing", "wholesaling", "manufacturing", "extracting", "intlInvestmentMgmt"].filter (has o ·)
  (cls.map fun k =>
    let b := pos (intField o k)
    charge .other s!"Washington B&O tax ({k})" b id (fun x => divR .halfUp (x * boRate k) 100000) (level := .state)
      (statute := s!"RCW {if k == "retailing" then "82.04.250(1)" else if k == "wholesaling" then "82.04.270" else if k == "manufacturing" then "82.04.240" else if k == "extracting" then "82.04.230" else "82.04.290(1)"}: {boRate k}/100000 of gross; {g.year}"))
  ++ (if !has o "services" || (g.year == 2025 && !boolField o "fromOct2025") then [] else
    let prior := pos (intField o "priorYearServiceGross")
    let group := if has o "affiliatedPriorYearServiceGross" then pos (intField o "affiliatedPriorYearServiceGross") else prior
    let r := serviceRate prior group
    [charge .other "Washington B&O tax (service and other activities)" (pos (intField o "services")) id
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
  let hh := if g.entity != .company && has h "waEmployeePremiums" then
    let o := h.getObjValD "waEmployeePremiums"
    let w := pos (intField o "wages")
    let careBp := if has o "waCaresRateBp" then intField o "waCaresRateBp" else 58
    (if boolField o "waCaresExempt" then [] else
      [charge .sscEmployee "WA Cares long-term services premium (employee)" w id (fun b => divR .halfUp (b * careBp) BP)
        (level := .state) (statute := s!"RCW 50B.04.080(1): {careBp} bp of all wages, no cap; {g.year}")])
    ++ (if !has o "pfmlTotalRateBp" then [] else
      let (emp, _) := pfmlShares g.year w (intField o "pfmlTotalRateBp") (intField o "pfmlFamilyShareBp")
      [flatCharge .sscEmployee "Washington paid family and medical leave premium (employee)" emp (level := .state)
        (base := min w (ssWageBase g.year))
        (statute := s!"RCW 50A.10.030(2)-(4): stated total rate {intField o "pfmlTotalRateBp"} bp, family share {intField o "pfmlFamilyShareBp"} bp; employee: family + 45 % of medical; wages to {ssWageBase g.year}")])
  else []
  let c := g.raw.getObjValD "company"
  let co := if g.entity == .company && has c "waPfml" then
    let o := c.getObjValD "waPfml"
    if intField o "employeesInWa" < 50 then [] else
    let ws := (arr (o.getObjValD "wages")).map (fun w => match w with | .num n => numToInt n | _ => 0)
    let er := ws.foldl (fun s w => s + (pfmlShares g.year w (intField o "pfmlTotalRateBp") (intField o "pfmlFamilyShareBp")).2) 0
    [flatCharge .sscEmployer "Washington paid family and medical leave premium (employer)" er (level := .state)
      (bearer := .employer) (statute := s!"RCW 50A.10.030(3), (5)(a): employer pays the medical premium not deducted (55 %); 50 or more employees in the state; {g.year}")]
  else []
  hh ++ co

def premiumFamily : Family :=
  { name := "2100 WA Cares and Washington paid family and medical leave premiums (stated wages)",
    covers := [.sscEmployee, .sscEmployer], run := fun _ g _ => premiumCharges g }

def families : List Family := [family, boFamily, premiumFamily]

#guard serviceRate 6000000 6000000 == 2100
#guard serviceRate 500000 500000 == 1500
#guard serviceRate 2000000 2000000 == 1750
#guard pfmlShares 2025 100000 92 4822 == (658, 262)

-- hand figures from the statute
#guard taxOn 322000 == 22540
#guard taxOn 1200000 == 89800
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int))]) 278000).relieved == 522000
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (-50000 : Int))]) 278000).gross == 0
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int)), ("charitableDonations", toJson (389000 : Int))]) 278000).relieved == 411000

end UsGlobal.WashingtonTaxes
