import NgTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Nigeria 2026: personal income tax under the Nigeria Tax Act 2025 (in force 1 January 2026)

Nigeria Tax Act 2025 (2025 No. 7, Official Gazette No. 117 Vol. 112, 26 June 2025; print copy
`R4/fetch/p15/ng_nta2025_gazette_print.pdf`, read by builder 3):
* s. 195 (g) repeals the Personal Income Tax Act Cap. P8: no consolidated relief allowance and no 1 % minimum tax for
  individuals (PITA s. 33, s. 37 and Sixth Schedule); the NTA has no counterpart (its only other "minimum tax" is the
  gas production credit proviso, s. 159 (3)).
* s. 30 (1)-(2): chargeable income = total income less eligible deductions: NHF, NHIS and Pension Reform Act
  contributions, owner-occupied mortgage interest, life insurance premiums and "(vi) rent relief of 20% of annual rent
  paid, subject to a maximum of N500,000".
* s. 58 and Fourth Schedule: "(a) First N800,000 at 0% ; (b) Next N2,200,000 at 15% ; (c) Next N9,000,000 at 18% ;
  (d) Next N13,000,000 at 21% ; (e) Next N25,000,000 at 23% ; and (f) Above N50,000,000 at 25%."
* s. 162 (1) (t): exempt "income of a person from an employment where such person earns gross income of national
  minimum wage or less from such employment". The current LIRS gazette s. 202 defines the extant wage by
  the National Minimum Wage (Amendment) Act 2024; the NASS print instead names Cap. N61 (version discrepancy logged).
  Official enacted-law publication: "the lowest-earning workers will now earn at least N70,000 a month"
  (President, 4 August 2024, https://statehouse.gov.ng/president-tinubus-broadcast-on-the-nationwide-protest/,
  SHA256 fa2a4c8f616dfc9e0870a321ed8c43e86cda48a0cd8d1fd6a2cecef0d98da237).
  NSIWC 30 September 2024 implementation circular, full evidence in owners/NG/MINIMUM_WAGE.md.
  This non-indexed 2024 amount remains the parameter for 2026 under the read extant-wage provision; later wage amendments unread.
The employee pension (8 %, PRA 2014 s. 4, unchanged) stays deductible (s. 30 (2) (a) (iii)). Annual rent paid: optional
input `ngRentPaid` (household, split as rental income). Builder 3. -/

namespace NgGlobal.Y2026.Pit
open TaxKernel

/-- Fourth Schedule (NTA 2025 s. 58). -/
def sched26 : Schedule :=
  Schedule.ofList [(0, 0), (800000, 1500), (3000000, 1800), (12000000, 2100), (25000000, 2300), (50000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide
def rentReliefPct : Int := 2000
def rentReliefMax : Int := 500000

/-- 2026 extant statutory wage: "at least N70,000 a month" (official publication quoted above). -/
def minimumWageMonthly2026 : Int := 70000

def jStr (j : Lean.Json) (k : String) : String :=
  match j.getObjVal? k with | .ok (.str s) => s | _ => ""

def jBoolFalse (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.bool false) => true | _ => false

def interestPayer (raw : Lean.Json) : String :=
  match raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => match o.getObjVal? TaxKernel.K.«interest».name with | .ok f => jStr f "payer" | _ => ""
  | _ => ""

def adultNonResident (raw j : Lean.Json) : Bool :=
  jBoolFalse j "resident" || TaxKernel.K.«ngNonResident».bool j || jBoolFalse raw "resident" || TaxKernel.K.«ngNonResident».bool raw

-- NTA 2025 NASS s. 162(1)(n) / LIRS s. 163(1)(n): Federal/State bond interest exempt (including ENG44 typedFacts assetKind="governmentSecurity").
def govBondInterestExempt (raw : Lean.Json) : Bool :=
  interestPayer raw == "government" || TaxKernel.K.«ngGovBondInterest».bool raw || jStr raw "assetKind" == "governmentSecurity"

-- NTA 2025 NASS s. 162(1)(s) / LIRS s. 163(1)(s): foreign-source interest brought into Nigeria through approved channels (including ENG44 documentationHeld on foreign interest).
def foreignApprovedInterestExempt (raw : Lean.Json) : Bool :=
  TaxKernel.K.«ngForeignApprovedChannelInterest».bool raw || TaxKernel.K.«ngApprovedChannelRemittance».bool raw ||
    (TaxKernel.K.«foreign».bool raw && TaxKernel.K.«documentationHeld».bool raw)

-- NTAA 2025 s. 51(5): 10 % deduction at source is final on individual short-term securities and corporate bonds (including ENG44 typedFacts assetKind).
def qualifyingSecurityInterestFinal (raw : Lean.Json) : Bool :=
  TaxKernel.K.«ngShortTermOrCorpBondInterest».bool raw ||
    (let sk := jStr raw "interestSecurityKind"; let ak := jStr raw "assetKind"
     sk == "shortTermSecurity" || sk == "corporateBond" || ak == "shortTermSecurity" || ak == "corporateBond")

/-- (tax, chargeable income, total income, pension) of one person.
NTA 2025 ss. 28(1), 28(2)(a)(iii) ("income from investing activities"), 28(2)(b)(iii)-(iv), 58 & Fourth Schedule;
NTAA 2025 s. 51(1)-(2), (5): non-exempt resident individual ordinary interest (including ordinary company/shareholder loan interest)
is included in Fourth Schedule PIT total income with credit for tax deducted at source. -/
def person (nmw : Option Int) (rent : Int) (a : Adult) (rental : Int) (militaryOfficer : Bool := false) (praArmedForcesMember : Bool := false) (ordInterest : Int := 0) (homeLoanInt : Int := 0) (gain : Int := 0) : Int × Int × Int × Int :=
  -- PRA2014 s5(1)(a): explicit Nigerian Armed Forces membership, independent of the wage-PIT flag.
  -- Assented official source and both-year qualifications: owners/NG/PRA_HELD_REVIEW.md.
  let pen := if praArmedForcesMember then 0 else NgTax.pension.amount a.wages
  let exempt := (militaryOfficer && decide (a.wages > 0)) || NgTax.earnsMinWageOrLess nmw a
  let empIncome := if exempt then 0 else a.wages - pen
  -- 2026-11-30: NTA 2025 s. 28 (2) (a): taxable income is the aggregate of business profits, employment income,
  -- investment income, other income "and (v) chargeable gains from the disposal of chargeable assets"; s. 58: taxed at
  -- the Fourth Schedule rates. The household `capitalGains` (net chargeable gains, half each for a couple) is included.
  let total := pos (empIncome + a.selfEmployment + rental + pos ordInterest + pos gain)
  -- NTA 2025 s. 30(1) & s. 30(2)(a)(iv),(vi): chargeable income = total income less eligible deductions (including interest on loans for developing an owner-occupied residential house and capped rent relief).
  let relief := min rentReliefMax (NgTax.pct rentReliefPct (pos rent)) + pos homeLoanInt
  let ti := pos (total - relief)
  (sched26.tax Rule.unitDown ti, ti, total, pen)

def out26 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let nmw := some minimumWageMonthly2026
  let rent := c.int? "ngRentPaid"
  -- NTA2025 LIRS163(1)(u)/NASS162(1)(u): "wages and salaries of military officers".
  -- Each flag states that adult's officer class and wage/salary income, from 1 January2026.
  -- National rule; both official source URLs/hashes/conditions: owners/NG/MILITARY_OFFICER.md.
  let adultJs := (TaxKernel.K.«adults».arr c.raw).toList
  let officers := adultJs.map (fun j => TaxKernel.K.«ngMilitaryOfficer».bool j)
  let members := adultJs.map (fun j => TaxKernel.K.«ngPraArmedForcesMember».bool j)
  let nonRes := adultJs.map (fun j => adultNonResident c.raw j)
  let intAmt := pos c.interest
  -- NTA 2025 NASS s. 162(1)(n),(s) / LIRS s. 163(1)(n),(s) exemptions; NTAA 2025 s. 51(2),(5) finality conditions.
  let intExempt := govBondInterestExempt c.raw || foreignApprovedInterestExempt c.raw
  let intSecFinal := !intExempt && qualifyingSecurityInterestFinal c.raw
  let ordIntFor (i : Nat) : Int :=
    if intExempt || intSecFinal || ((nonRes[i]?).getD (adultNonResident c.raw Lean.Json.null)) then 0
    else share intAmt i
  let finalIntTax : Int :=
    if n == 0 || intAmt == 0 || intExempt then 0
    else if intSecFinal then NgTax.pct 1000 intAmt
    else sumInts ((List.range n).map fun i =>
      if (nonRes[i]?).getD (adultNonResident c.raw Lean.Json.null) then NgTax.pct 1000 (share intAmt i) else 0)
  let hli := pos ((c.int? "homeLoanInterest").getD ((c.int? "ngHomeLoanInterest").getD 0))
  let preNets := (c.adults.zip (List.range n)).map fun (a, i) =>
    let pen := if (members[i]?).getD false then 0 else NgTax.pension.amount a.wages
    let ex := (((officers[i]?).getD false) && decide (a.wages > 0)) || NgTax.earnsMinWageOrLess nmw a
    let emp := if ex then 0 else a.wages - pen
    let tot := pos (emp + a.selfEmployment + share c.rentalIncome i + pos (ordIntFor i) + share (pos c.capitalGains) i)
    pos (tot - min rentReliefMax (NgTax.pct rentReliefPct (pos (share (rent.getD 0) i))))
  let hliFor := NgTax.allocHhDed preNets hli
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person nmw (share (rent.getD 0) i) a (share c.rentalIncome i) ((officers[i]?).getD false) ((members[i]?).getD false) (ordIntFor i) (hliFor i)
      (share (pos c.capitalGains) i)
  Out.make c "NG" "NGN" (sumInts (rs.map (·.1)) + finalIntTax) (employeeSocial := sumInts (rs.map (·.2.2.2)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2.1))), Out.d "totalIncome" (sumInts (rs.map (·.2.2.1))),
      Out.dStr "law" "Nigeria Tax Act 2025 (from 1 January 2026; PITA repealed)"])
    (unsupported := (if members.any id then ["PRA2014 s5(1)(a): declared Nigerian Armed Forces member has no compulsory scheme contribution; s4(7) voluntary contributions not represented"] else []) ++ (if officers.any id then ["Military-officer wages/salaries exemption applied per adult (NTA2025 LIRS163(1)(u)/NASS162(1)(u)); PRA Nigerian membership is a separate ngPraArmedForcesMember fact"] else []) ++ (if rent.isNone then ["NTA 2025 s. 30 (2) (a) (vi) rent relief (20 % of annual rent paid, max N500,000) needs ngRentPaid; not applied"] else []) ++ [
      "National Housing Fund and NHIS contributions and life insurance premiums (NTA 2025 s. 30 (2) (a) (i), (ii), (v)) not modelled",
      "dividends: 10 % franked final withholding (NTAA 2025 s. 51(3)); ordinary resident individual interest included in Fourth Schedule PIT taxable income with credit for tax deducted at source (NTA 2025 ss. 28(2)(a)(iii), 28(2)(b)(iv), 58; NTAA 2025 s. 51(1)-(2), (5)); short-term security/corporate bond finality (ngShortTermOrCorpBondInterest), Federal/State bond exemption (incomePayers.interest.payer=government / ngGovBondInterest) and approved-channel foreign interest exemption (ngForeignApprovedChannelInterest) use explicit inputs",
      "pensions not modelled; household capitalGains is taken as net chargeable gains in taxable income (NTA 2025 s. 28 (2) (a) (v), s. 58; half each for a couple); the Part VIII exemptions (e.g. shares below the disposal thresholds, principal residence) need asset facts",
      "PRA2014 s120 monthly emoluments are contract-defined total, not less than basic salary plus housing and transport; ordinary estimate uses total wages; actual payments, employer count and voluntary contributions not represented"])

/-- `computeWith` is set too: a `{ c with compute }` update keeps the old default `computeWith` closure. -/
def k26 : Country :=
  { NgTax.country with
    name := "Nigeria (Nigeria Tax Act 2025)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

/- The 2026 line goes through `out26` (h1-like: 18,000,000 of wages, 8 % pension; 2025 2,923,520). -/
def h1 : HouseholdLine := { id := "h1", adults := [NgTax.adultW 18000000] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NgTax.country.computeWith [] h1).incomeTax = 2923520
/- 2026: total income 16,560,000: 330,000 + 1,620,000 + 4,560,000 x 21 % = 2,907,600. -/
#guard (k26.computeWith [] h1).incomeTax = 2907600

def evidence : String :=
  "Nigeria Tax Act 2025 (2025 No. 7, Gazette No. 117 Vol. 112) s. 30 (eligible deductions; rent relief 20 % max N500,000; no CRA), s. 58 and Fourth Schedule (0 % to N800,000, 15/18/21/23 %, 25 % above N50,000,000), s. 162 (1) (t); PITA repealed (s. 195 (g)), no minimum tax for individuals"
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched26_progressive : sched26.progressive = true := by decide

/- Fourth Schedule: cumulative tax at N50,000,000 = 330,000 + 1,620,000 + 2,730,000 + 5,750,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched26.ticks 50000000 = (330000 + 1620000 + 2730000 + 5750000) * BP
#guard sched26.tax Rule.unitDown 800000 = 0
#guard sched26.tax Rule.unitDown 3000000 = 330000

/- Year boundary. 840,000 of wages, no minimum-wage input: 2025 (CRA, 7 %/11 %) 34,006; 2026: total income 772,800
is inside the 0 % band. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NgTax.person none (NgTax.adultW 840000) 0).1 = 34006
#guard (person none 0 (NgTax.adultW 840000) 0).1 = 0
/- 100,000 of wages: 2025 the 1 % minimum tax (920); 2026 no minimum tax. -/
#guard (NgTax.person none (NgTax.adultW 100000) 0).1 = 920
#guard (person none 0 (NgTax.adultW 100000) 0).1 = 0
/- 5,000,000 of wages: 2025 627,200; 2026 330,000 + 1,600,000 x 18 % = 618,000; with N3,000,000 rent paid the relief
is capped at N500,000: 330,000 + 1,100,000 x 18 % = 528,000; N2,000,000 rent: relief 400,000, 546,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NgTax.person none (NgTax.adultW 5000000) 0).1 = 627200
#guard (person none 0 (NgTax.adultW 5000000) 0).1 = 618000
#guard (person none 3000000 (NgTax.adultW 5000000) 0).1 = 528000
#guard (person none 2000000 (NgTax.adultW 5000000) 0).1 = 546000
/- Direct parameter helper: N70,000 a month; country year supplies the statutory amount. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person (some 70000) 0 (NgTax.adultW 840000) 0).1 = 0
/- Top band: 60,000,000 of self-employment income: 10,430,000 + 10,000,000 x 25 %. -/
#guard (person none 0 { age := 40, wages := 0, selfEmployment := 60000000, pension := 0 } 0).1 = 12930000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 { id := "statutory-minimum-2026", adults := [NgTax.adultW 840000] }).incomeTax = 0
#guard (out26 { id := "ordinary-above-minimum-2026", adults := [NgTax.adultW 1000000] }).incomeTax = 18000
-- NTA 2025 s. 30(1) & s. 30(2)(a)(iv): wages N5,000,000 -> total N4,600,000; homeLoanInterest N600,000 -> chargeable N4,000,000 -> 330,000 + 1,000,000 * 18% = N510,000 (vs N618,000 without loan interest).
#guard (out26 { id := "hli-2026", adults := [NgTax.adultW 5000000], raw := Lean.Json.mkObj [("homeLoanInterest", Lean.Json.num 600000)] }).incomeTax = 510000


-- provenance: statute (NTA 2025 s. 163 / Fifth Schedule: employment income of the national minimum wage or less exempt; N70,000 x 12 = N840,000)
#guard NgTax.earnsMinWageOrLess (some minimumWageMonthly2026) (NgTax.adultW 840000) == true
#guard NgTax.earnsMinWageOrLess (some minimumWageMonthly2026) (NgTax.adultW 840001) == false
-- provenance: statute (NTAA 2025 s. 51: final withholding 10 % on qualifying interest; 10 % x 1,234,567 = 123,456.7 -> 123,456; no wages)
#guard (out26 { id := "i", adults := [NgTax.adultW 0], interest := 1234567, raw := Lean.Json.mkObj [("ngShortTermOrCorpBondInterest", Lean.Json.bool true)] }).incomeTax == 123456
#guard (out26 { id := "i", adults := [NgTax.adultW 0], interest := 1234567, raw := Lean.Json.mkObj [("resident", Lean.Json.bool false)] }).incomeTax == 123456

end NgGlobal.Y2026.Pit
