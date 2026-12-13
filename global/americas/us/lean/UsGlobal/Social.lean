import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# United States 2025: employer FICA and FUTA (2200)

Source: 26 U.S.C. (Cornell LII, current Code; `us/law/usc26_31*.txt`, `usc26_33*.txt`).
* **§ 3111 (a)** "an excise tax … equal to 6.2 percent of the wages (as defined in section 3121 (a))": wages up to the
  contribution and benefit base, $176,100 for 2025 (the 1.x model's `Compare.Us.wageBase`, from 89 FR 85276);
  **§ 3111 (b)** "1.45 percent of the wages".
* **§ 3301** "equal to 6 percent of the total wages (as defined in section 3306 (b))"; **§ 3306 (b) (1)** wages above
  "$7,000" are excluded; **§ 3302 (b)** the credit for state contributions "shall not exceed 90 percent of the tax":
  0.6 % net before California's 2025 1.2 % credit reduction (§ 3302 (c) (2)); total 1.8 % in the 2025 California family.
* California UI/ETT and employee SDI are selected by attributed covered employment; SDI annual sources are cited below.

**P7 triage pass (2026-11-21): 3000 California Employment Training Tax**, re-filed from the P4 C entry "California UI and
ETT" (OECD Guide §40: a levy on payroll that confers no entitlement to benefit is 3000, not 2000; §47). Cal. Unemployment
Insurance Code (lexifina/united-states-california-law, Legislative Counsel database snapshot 2016-11-27, commit 3e9e994dd132):
* **§ 976.6**: "every employer, except an employer defined by Section 676, 684, or 685, and except an employer that has
  elected an alternate method of financing ... shall pay into the Employment Training Fund contributions at the rate of
  0.1 percent of wages specified in Section 930" (as amended by Stats. 2001, Ch. 111).
* **§ 930**: "'Wages' does not include remuneration in excess of seven thousand dollars ($7,000) paid to an individual by
  an employer during any calendar year".
At most $7 per employee and year. Grade B: the text read is a 2016 snapshot (sections last amended 2001 and 1984); its
2025 wording was not read from a 2025 text. California UI contributions stay in the P4 C entry.
-/

namespace UsGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

def oasdi : Contribution := Contribution.flatCapped "OASDI (employer)" 620 Compare.Us.wageBase

-- provenance: property (well-formedness of the parameter record)
theorem oasdi_valid : TaxKernel.Contribution.wf oasdi = true := by decide
def hi : Contribution := { name := "Hospital insurance (employer)", sched := Schedule.flat 145 }

-- provenance: property (well-formedness of the parameter record)
theorem hi_valid : TaxKernel.Contribution.wf hi = true := by decide
def futa : Contribution := Contribution.flatCapped "FUTA (net of the § 3302 credit)" 60 7000

-- provenance: property (well-formedness of the parameter record)
theorem futa_valid : TaxKernel.Contribution.wf futa = true := by decide

/-- California's 2025 FUTA credit reduction: 26 U.S.C. § 3302 (c) (2),
https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap23-sec3302.htm.
IRS Schedule A (Form 940) 2025 p. 2, created 2025-11-12:
https://www.irs.gov/pub/irs-prior/f940sa--2025.pdf, California 1.2 %.
The model's California employer pays 0.6 % after the ordinary credit plus 1.2 %,
on the first $7,000 (§ 3306 (b) (1)); wages are subject to state unemployment tax.
The generic `futa` remains available to the separately dated 2026 model. -/
def futaCalifornia2025 : Contribution :=
  Contribution.flatCapped "FUTA (California 2025 credit reduction included)" 180 7000

-- provenance: property (well-formedness of the parameter record)
theorem futaCalifornia2025_valid : TaxKernel.Contribution.wf futaCalifornia2025 = true := by decide

/-- Section 3302(d)(2): California credit reduction concerns wages attributable to that State. -/
def californiaFutaWages (g : CanonGlobal) : Bool :=
  let j := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw
  TaxKernel.K.«futaWageState».str j == "CA"

/-- California STATE SDI, ordinary covered employment, annual 2025/2026.
EDD Rates and Withholding, modified2026-11-19,
https://edd.ca.gov/en/payroll_taxes/rates_and_withholding ; held official SHA256
5642e20627338eff4330e317e7b304b97d0a70ce857a1378ec10ac3ccdfdde59.
"The SDI withholding rate for 2025 is 1.2 percent" =120basis points;
"The SDI withholding rate for 2026 is 1.3 percent" =130basis points.
"Effective January 1, 2024, Senate Bill 951 removes the taxable wage limit
and maximum withholdings for each employee subject to SDI contributions."
CUIC602/603 coverage attribution is read in official EDD DE231D Rev13(2-22),
https://edd.ca.gov/siteassets/files/pdf_pub_ctr/de231d.pdf : tests apply
"to each employee, not the employer". Ordinary covered cash wages default
from each adult; caSdiCoveredWages can supply a different established base.
California attribution is modelled; valid voluntary-plan/state-plan exclusion
facts are input overrides. Private-plan contributions and eligibility facts
are not computed. Existing integer-dollar output truncation is retained. -/
def sdiF : Family :=
  { name := "2100 California State Disability Insurance", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
      let h := g.household.raw
      let raw := (TaxKernel.K.«adults».arr h).toList
      (g.household.adults.zip raw).zipIdx.flatMap fun ((a, j), i) =>
        let wageState := TaxKernel.K.«caSdiWageState».str j
        let inCalifornia := if wageState == "" then californiaFutaWages g else wageState == "CA"
        let excluded := TaxKernel.K.«caSdiExcluded».bool j || TaxKernel.K.«caSdiExcluded».bool h
          || TaxKernel.K.«caSdiVoluntaryPlan».bool j || TaxKernel.K.«caSdiVoluntaryPlan».bool h
        if !inCalifornia || excluded then [] else
        -- California UIC 634.5(b), EDD DE231TE Rev1(5-16), p9: ministers are
        -- "Not subject unless an approved elective coverage agreement is in effect."
        -- Held official table SHA256 b4f1e990cf96c6ec5bf6c48a60ece35f0b37bc03efaa6509b1e7133ff53c8606.
        -- The minister flag identifies qualifying services; separate covered employment remains taxable.
        let ordinaryWages := if TaxKernel.K.«minister».bool j then
          max 0 (min a.wages (TaxKernel.K.«nonministerWages».int j)) else a.wages
        -- An explicit established covered base can include approved elective coverage.
        let coveredWages := max 0 (match j.getObjVal? TaxKernel.K.«caSdiCoveredWages».name with
          | .ok _ => TaxKernel.K.«caSdiCoveredWages».int j
          | .error _ => ordinaryWages)
        -- EDD annual SDI rows: 2025 "1.2 percent"; 2026 "1.3 percent"; no wage cap.
        let rate : Int := if g.year == 2025 then 120 else 130
        [charge .sscEmployee "California State Disability Insurance (employee)" coveredWages id
          (fun wages => divR .down (wages * rate) 10000)
          (event := s!"adult {i+1}") (level := .state)
          (statute := "California STATE: CUIC602/603 jurisdiction (EDD DE231D Rev13(2-22)); EDD Rates and Withholding annual SDI rows2025=1.2%,2026=1.3%, SB951 removes wage cap from2024; ordinary state-plan covered wages, voluntary-plan/excluded employment supplied separately")] }

/-- usbaws1 (30 Nov 2026): § 3302 (c) (2) credit reductions by year and wage state.
IRS Schedule A (Form 940) 2025 (irs.gov/pub/irs-prior/f940sa--2025.pdf, sha256 725880341c4703e2...), p. 2:
"The credit reduction rate for California is 0.012 (1.2%). The credit reduction rate for the U.S. Virgin
Islands is 0.045 (4.5%)." Schedule A (Form 940) for 2026 (irs.gov/pub/irs-pdf/f940sa.pdf, created 11/17/26,
sha256 0aa690d3d5f71fa1...), p. 2: "Credit reduction state for 2026. The credit reduction rate for California
is 0.015 (1.5%)." Applies to FUTA taxable wages also subject to that state's unemployment tax (`futaWageState`). -/
def futaReductionBp (year : Int) (st : String) : Int :=
  if st == "CA" then (if year == 2025 then 120 else if year == 2026 then 150 else 0)
  else if st == "VI" && year == 2025 then 450 else 0

def futaWageStateOf (g : CanonGlobal) : String :=
  let j := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw
  TaxKernel.K.«futaWageState».str j

def sscF : Family :=
  let ca := employerFamily "2200 employer FICA and FUTA" [oasdi, hi, futaCalifornia2025]
    "26 U.S.C. § 3111 (a) 6.2 % to $176,100, (b) 1.45 %; §§ 3301, 3306 (b) (1), 3302 (c) (1)-(2): FUTA 0.6 % plus California 2025 credit reduction 1.2 % on $7,000; IRS Schedule A (Form 940) 2025 p. 2"
  let ordinary := employerFamily "2200 employer FICA and FUTA" [oasdi, hi, futa]
    "26 U.S.C. § 3111 (a) 6.2 % to $176,100, (b) 1.45 %; §§ 3301, 3306 (b) (1): ordinary FUTA 0.6 % on first $7,000 after full ordinary state credit"
  { ca with run := fun args g prev =>
      let st := futaWageStateOf g
      let red := futaReductionBp g.year st
      if st == "CA" && g.year == 2025 then ca.run args g prev
      else if red > 0 then
        (employerFamily "2200 employer FICA and FUTA"
          [oasdi, hi, Contribution.flatCapped s!"FUTA ({st} {g.year} credit reduction included)" (60 + red) 7000]
          s!"26 U.S.C. § 3111 (a), (b); §§ 3301, 3306 (b) (1), 3302 (c) (2): FUTA 0.6 % plus {st} {g.year} credit reduction {red} bp on $7,000; IRS Schedule A (Form 940) {g.year} p. 2").run args g prev
      else ordinary.run args g prev }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard futaReductionBp 2026 "CA" == 150
#guard futaReductionBp 2025 "VI" == 450

/-- Cal. UIC § 976.6: 0.1 % of wages as defined in § 930 (the first $7,000 per employee and year). -/
def ett : Contribution := Contribution.flatCapped "Employment Training Tax (California)" 10 7000

-- provenance: property (well-formedness of the parameter record)
theorem ett_valid : TaxKernel.Contribution.wf ett = true := by decide

def ettF : Family :=
  let f := employerFamily "3000 California Employment Training Tax" [ett]
    "Cal. Unemployment Insurance Code § 976.6 (0.1 %), § 930 (first $7,000 per employee); EDD DE 231D (CUIC §§ 602, 603: California employment coverage)" (oecd := .payroll) (level := .state)
  { f with run := fun args g prev => if californiaFutaWages g then f.run args g prev else [] }

/-- 2025 fix (builder 5, research reviewer I c2025/us.json entry 17): California UI (employer). Cal. UIC § 930: wages
exclude remuneration above $7,000 a year per employee; § 982 (a), (b): a new employer pays 3.4 percent (the
statutory default here; experience rates under § 977 schedules and the § 977.5 surcharge need the EDD reserve
account, not an input). -/
def ui : Contribution := Contribution.flatCapped "California UI (employer)" 340 7000

-- provenance: property (well-formedness of the parameter record)
theorem ui_valid : TaxKernel.Contribution.wf ui = true := by decide

def uiF : Family :=
  let f := employerFamily "2200 California UI (employer)" [ui]
    "Cal. Unemployment Insurance Code § 982 (a), (b) (new employer 3.4 %), § 930 (first $7,000 per employee); EDD DE 231D (CUIC §§ 602, 603: California employment coverage)" (level := .state)
  { f with run := fun args g prev => if californiaFutaWages g then f.run args g prev else [] }

def families : List Family := [sscF, ettF, uiF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let wages := g.household.adults.any (·.wages > 0) || g.company.payroll > 0
  when (wages && californiaFutaWages g) "California UI charged at the new-employer rate 3.4 % (UIC § 982): experience rates (§ 977 schedules, § 977.5 surcharge) need the EDD reserve account; ETT charged at 0.1 % of the first $7,000 (employer types of UIC §§ 676, 684, 685 and reimbursable employers not inputs); one employer per adult"
  ++ when (wages && !californiaFutaWages g) "California UI and ETT not selected without California-attributed wages; multistate employment allocation needs further facts (CUIC §§ 602, 603; EDD DE 231D)"
  ++ when (wages && californiaFutaWages g) (if g.year == 2025 then
    "California FUTA credit reduction 1.2 % applied to wages marked attributable to California (26 U.S.C. § 3302 (c) (2), (d) (2); IRS Schedule A 2025)"
    else "California FUTA credit reduction 1.5 % applied to wages marked attributable to California (26 U.S.C. § 3302 (c) (2), (d) (2); DOL final 2026 table)")
  ++ when (wages && !californiaFutaWages g) "California FUTA credit reduction not selected without California-attributed wage input; ordinary full state credit presumed"


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oasdi.amount 73520 == 4558
#guard oasdi.amount 300000 == 10918
#guard hi.amount 73520 == 1066
#guard futa.amount 73520 == 42
#guard futaCalifornia2025.amount 73520 == 126
#guard futaCalifornia2025.amount 5000 == 90
#guard futaCalifornia2025.amount 0 == 0
#guard ett.amount 73520 == 7
#guard ett.amount 5000 == 5
-- 2025 fix guards (builder 5): 3.4 % of the first $7,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ui.amount 73520 == 238
#guard ui.amount 5000 == 170
#guard ui.amount 7000 == 238

end UsGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/usc26_3101_olrc_20261211.txt: "l insurance (1) In general In addition to the tax imposed by the preceding subsection, there is hereby imposed on the income of every individual a tax equal to 1.45 percent of the wages (as defined in", quoted; HI 1.45 %): earnings 10,000 and 50,000, below any ceiling, bear 145 and 725
#guard UsGlobal.Social.hi.amount 10000 == 145
#guard UsGlobal.Social.hi.amount 50000 == 725
-- B3 social statute tests: end

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/usc26_3111_olrc_20261211.txt, 26 USC 3111 (a): "equal to 6.2 percent of the wages", wages capped at the contribution and benefit base (3121 (a) (1)); law/fr_2025-19763_ssa_cola2026_20261211.txt: "the current base ($176,100)" (2025), quoted): ceiling 176,100, rate 6.2 %: ticks (rate bp x earnings) at 176,099 / 176,100 / 176,101 = 109,181,380 / 109,182,000 / 109,182,000; earnings above 176,100 add nothing, 176,099 counts less
#guard UsGlobal.Social.oasdi.ticks 176099 == 109181380
#guard UsGlobal.Social.oasdi.ticks 176100 == 109182000
#guard UsGlobal.Social.oasdi.ticks 176101 == 109182000
#guard UsGlobal.Social.oasdi.ticks 176101 == UsGlobal.Social.oasdi.ticks 176100 && UsGlobal.Social.oasdi.ticks 352200 == UsGlobal.Social.oasdi.ticks 176100
#guard decide (UsGlobal.Social.oasdi.ticks 176099 < UsGlobal.Social.oasdi.ticks 176100)
-- provenance: statute (law/usc26_3306_olrc_20261211.txt, 26 USC 3306 (b) (1): wages exclude remuneration after "$7,000 with respect to employment has been paid to an individual by an employer during any calendar year"; 3301: "6 percent", less the 5.4 % credit: law/dol_futa_final_credit_states_2026_20261211.txt "a FUTA tax rate of 0.6% (on the first $7,000 of wages paid)", quoted): ceiling 7,000, rate 0.6 %: ticks (rate bp x earnings) at 6,999 / 7,000 / 7,001 = 419,940 / 420,000 / 420,000; earnings above 7,000 add nothing, 6,999 counts less
#guard UsGlobal.Social.futa.ticks 6999 == 419940
#guard UsGlobal.Social.futa.ticks 7000 == 420000
#guard UsGlobal.Social.futa.ticks 7001 == 420000
#guard UsGlobal.Social.futa.ticks 7001 == UsGlobal.Social.futa.ticks 7000 && UsGlobal.Social.futa.ticks 14000 == UsGlobal.Social.futa.ticks 7000
#guard decide (UsGlobal.Social.futa.ticks 6999 < UsGlobal.Social.futa.ticks 7000)
-- B4 contribution ceiling statute tests: end
