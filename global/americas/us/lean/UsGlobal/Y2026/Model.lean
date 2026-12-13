import UsGlobal.Model
import UsGlobal.Y2026.PitLine
import UsGlobal.Y2026.Consumption
import UsGlobal.Y2026.Social
import UsGlobal.Y2026.Property
import UsGlobal.Y2026.Capital
import UsGlobal.Y2026.Transfers
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/us.json` (Rev. Proc. 2025-32, Notice 2025-67 and the US Code from the lexifina repositories;
CDTFA and SSA pages). Ledger rows: `y2026/ledger/CHANGES.jsonl` (cc US).

| 2025 family | 2026 | evidence |
|---|---|---|
| PIT (1.x Form 1040, `ofLine`) | changed: `pitLine26` (the 1.x copy with 2026 parameters) | `pitEvidence` |
| 5112 California sales and use tax | changed (A) | 9.750 % to 30.9.2026, 10.250 % from 1.10.2026 (LA County 0.50 % tax, CDTFA-823 rev. 10-26) |
| 5121 federal and California excises | changed: `Y2026.Consumption` (CA fuel, dated 1.7.2026) | CDTFA tables (B) |
| 5123 customs import duties (HTSUS) | unchanged (A) | HTS 2026 Basic + current release: the 21 modelled lines as in 2025HTSRev32 (research reviewer H) |
| 1200 Federal corporate income tax (+ withholding) | unchanged | §§ 11, 881, 1442 not amended |
| 1100 capital income and gains (stacked) | changed: stacked on the 2026 PIT | `Y2026.Capital` |
| 2200 employer FICA and FUTA | changed: base $184,500 | `Y2026.Social` |
| 3000 California Employment Training Tax | unchanged | UIC §§ 930, 976, 976.6 not amended |
| 4300 federal estate and gift tax | changed: BEA $15,000,000 | `Y2026.Property` |
| 5200 California vehicle license fee | unchanged | R&TC §§ 10751-10753.2 not amended |
| 4100 property tax (Los Angeles) | unchanged (A; errata reviewer H6 us 19, builder 5) | 1 % general levy; voter debt rates not modelled |
| 4400 documentary transfer taxes | changed: county DTT only; City RPTT and ULA grade C | `Y2026.Transfers` |
-/

namespace UsGlobal.Y2026
open TaxKernel TaxKernel.Global

def pitEvidence : String :=
  "Form 1040 for 2026: § 1 (j) brackets, § 63 (c) standard deduction ($16,100 / $32,200 / $24,150), § 63 (f) ($1,650 / $2,050), § 1 (j) (5) (B) amounts, § 55 (d) (exemption 90,100 / 140,200 / 70,100; phase-out from 500,000 / 1,000,000 at 50 %), § 55 (b) (244,500), § 32 (Rev. Proc. 2025-32 § 4.06), § 199A (e) (2) (201,750 / 403,500), (b) (3) ranges 75,000 / 150,000 and (i) $400 minimum: Rev. Proc. 2025-32 §§ 4.01-4.26 and Pub. L. 119-21 §§ 70105, 70107; § 170 (p) ($1,000 / $2,000 for non-itemizers), § 170 (b) (1) (I) (0.5 % floor), § 68 (2/37): Pub. L. 119-21 §§ 70424, 70425, 70111 (united-states-law title-26); § 219 (b) (5) $7,500 + $1,100, § 25B (b) $48,500 / $52,500 / $80,500: Notice 2025-67; OASDI base $184,500 (SSA, FR 2025-19763); § 24 ($2,200, refundable $1,700), § 151 (d) (5) (C) ($6,000), § 1411, § 3101 (b) (2) unchanged"

def ev (s : String) : String := s ++ " (united-states-law / united-states-california-law versions to 2026-11; y2026/research/us.json)"

def familyYear (n : String) : FamilyYear :=
  match n with
  | "2100 California State Disability Insurance" => .same "California STATE: EDD Rates and Withholding2026 SDI1.3percent, no wage cap afterSB951;2025row1.2percent separately read; CUIC602/603 attribution perEDD DE231D; ordinary state-plan covered employment and supplied exclusion/voluntary-plan facts; family dispatches by g.year."
  | "5121 Missouri highway motor fuel refund" => .same "RSMo142.803(3),142.822 and301.010(20), dated officialtexts read2026-11-26; FYending2025 ten cents/gallon,FYending2026 twelve and a half cents/gallon; timely original verified paid-tax claim,grossweight<=26000lb; negative grossrefund,interest excluded."
  | "5121 Missouri gross other tobacco tax" => .same "RSMo149.011,149.160,149.170 current official Revisor texts effective1993/1994 read2026-11-26; gross10%manufacturer invoice base before discounts, separate remittance deduction excluded; explicit established facts."
  | "5121 Missouri consumer motor fuel tax" => .same "RSMo142.803 current effective2021-08-28 text: ordinary motor fuel17c plus12.5c on/after2025-07-01; CNG/LNG/propane17c after2024, reciprocating aviation9c. Explicit year/month/category/eligibility facts; both2025and2026 rates read2026-11-26."
  | "5121 federal and California excises" => .replace (UsGlobal.States.wrapConsumption Consumption.families)
  | "1200 Federal corporate income tax" =>
    .same (ev "26 U.S.C. §§ 11 (b) (21 %), 881 (a), 1442; § 163 (j) (1)-(3), (8) (A) (v) (Pub. L. 119-21 § 70303; Rev. Proc. 2025-32 § 4.30 $32,000,000 gross receipts test for 2026 read via g.year)")
  | "1100 capital income and gains (all disposals) stacked on the 1.x model" => .replace Capital.families
  | "2200 employer FICA and FUTA" => .replace (Social.families.map UsGlobal.SocialX.wrap)
  | "3000 California Employment Training Tax" =>
    .same (ev "Cal. UIC §§ 930, 976, 976.6 (0.1 % on the first $7,000) not amended (no chaptered statute of 2025-26 touches them)")
  | "1200 California corporation franchise tax" =>
    .same (ev "Cal. R&TC § 23151 (last amended Stats. 2015 ch. 303), § 23153 and § 24416.24 (NOL suspension, taxable years 2024 to 2026) not amended 2024-06-01..2026-11-22 (research reviewer I, c2025/us.json entry 7)")
  | "2200 California UI (employer)" =>
    .same (ev "Cal. UIC §§ 930, 977, 977.5, 982 not amended 2024-06-01..2026-11-22 (research reviewer I, c2025/us.json entry 17)")
  | "4300 federal estate and gift tax" => .replace (UsGlobal.States.wrapProperty (Property.families.map UsGlobal.TransferX.wrapEstate))
  | "5200 California vehicle license fee" =>
    .same (ev "Cal. R&TC §§ 10751, 10752, 10752.1, 10753, 10753.2 not amended (no chaptered statute of 2025-26 touches them)")
  | "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)" => .replace (UsGlobal.States.wrapProperty (UsGlobal.NjRtf.wrapLa Transfers.families))
  | "4400 city transfer taxes (Santa Monica, Berkeley)" => .same "City of Santa Monica Measure GS and City of Berkeley 2026 transfer tax pages, fetched 2026-12-01 (UsGlobal/CityTransfer.lean)"
  | "4400 New Jersey graduated percent fee" => .same "N.J.S.A. 46:15-7.2 graduated percent fee from 2025-07-10, NJ Treasury realty page fetched 2026-12-01 (UsGlobal/CityTransfer.lean)"
  | "4400 New Jersey graduated percent fee (P.L. 2025, c. 69)" =>
    .same "P.L. 2025, c. 69 in force 10 July 2025 (N.J. Division of Taxation notices read 3 Dec 2026): graduated percent fee on the grantor, unchanged for 2026 (A)"
  | "4400 New Jersey deed realty transfer fee" => .same "N.J.A.C. 18:16-4.2(a),(b),(e): base RTF schedule retained in NJ Treasury current schedule updated 2026-11-13; separate graduated percent fee excluded; explicit category eligibility supplied"
  | "4400 Washington state real estate excise tax" => .same "RCW 82.45.060(1)(b), (2)(a)-(d) (https://app.leg.wa.gov/RCW/default.aspx?cite=82.45.060); Washington DOR 2023 thresholds (https://dor.wa.gov/taxes-rates/other-taxes/real-estate-excise-tax)"
  | "5112 California sales and use tax" => .replace (UsGlobal.States.wrapConsumption Consumption.salesFamilies)
  | "5123 customs import duties (HTSUS)" =>
    .same (ev "USITC HTS 2026 Basic and the current release (read 2026-11-22): every modelled line (21 lines) has the same general and special columns as 2025HTSRev32; Chapter 99 additional duties stay unsupported (research reviewer H, A)")
  | "4100 King County annual real property tax" => .same "RCW84.52.010 version effective until2027-01-01; WAC458-19-005(2)(n); separately published King County Assessor2026 levy rates; KingProperty.levyRate dispatches by year"
  | "4100 property tax (Los Angeles)" =>
    -- Cal. Const. art. XIII A § 1 (a) 1% general levy plus § 1 (b) voter-approved debt-service
    -- rates per TRA; per-TRA rates from LA County Secured Tax Roll (Treasurer & Tax Collector,
    -- open data FY 2025-26 and FY 2026-27, fetched 2026-11-26); modelled in UsGlobal.LaAdValorem;
    -- applies the 2026 TRA table when g.year == 2026, 2025 table when g.year == 2025.
    .replace [UsGlobal.Transfers.propF]
  | "1200 BEAT (§ 59A) and corporate alternative minimum tax (§ 55)" => .same "26 U.S.C. §§ 55, 56A, 59 (k), 59A as amended by Pub. L. 119-21 § 70323 (BEAT 10.5 % for taxable years beginning after 31 December 2025, 10 % before); the family reads g.year (UsGlobal/CorpX.lean minTaxF)"
  | "1100 state income tax (as given)" => .same "input-driven: the state income tax the line states, less elective-tax credits (UsGlobal/CorpX.lean)"
  | n => if UsGlobal.States.names.contains n then .same "state and local families (UsGlobal/States.lean) read g.year" else .unknown

/-- Expatriation: the mark-to-market tax (2 Dec 2026). 26 U.S.C. 877A (a) (1): «All property of a covered expatriate
shall be treated as sold on the day before the expatriation date for its fair market value»; (a) (2): the gain is
taken into account for the year of the sale; (a) (3): the amount includible is reduced (not below zero) by the
exclusion, $910,000 for taxable years beginning in 2026 (Rev. Proc. 2025-32 s. 4.38). 877A (g) (1) (A) with 877 (a)
(2): a covered expatriate is an expatriate whose average annual net income tax for the 5 preceding taxable years is
more than $211,000 (2026, Rev. Proc. 2025-32 s. 4.37), or whose net worth is $2,000,000 or more, or who fails to
certify compliance for the 5 preceding years; 877A (g) (1) (B): the first two tests do not apply to a citizen of two
countries from birth still taxed as a resident of the other, or to a person who relinquishes before age 18 1/2 (each
with not more than 10 years of United States residence). Household key `usExpatriation`: {`netWorth`,
`averageIncomeTax`, `certified` (absent: true), `exception` (the 877A (g) (1) (B) facts), `deemedGain` (net gain on
all property at fair market value on the day before the expatriation date)}. The gain above the exclusion is taxed as
a capital gain of the year on top of the household's other income (income tax and net investment income tax with it
less without it). Not modelled: deferred compensation and specified tax deferred accounts (877A (d), (e)), the
election to defer payment (877A (b)), the tax on later gifts from a covered expatriate (2801). No key: no charge. -/
def expatFamily : Family :=
  { name := "1100 expatriation mark-to-market (26 U.S.C. 877A)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let c := g.household
      match c.raw.getObjVal? TaxKernel.K.«usExpatriation».name with
      | .ok e =>
        let covered := !TaxKernel.K.«certified».bool e true
          || ((TaxKernel.K.«averageIncomeTax».int e > 211000 || TaxKernel.K.«netWorth».int e ≥ 2000000) && !TaxKernel.K.«exception».bool e)
        let gain := max (TaxKernel.K.«deemedGain».int e - 910000) 0
        if !covered || gain ≤ 0 then [] else
        let t := stackedTax (pitOf26 args) c { capitalGains := gain }
        [flatCharge .pit "Income tax on the deemed sale at expatriation (mark to market)" t (base := gain)
          (statute := "26 U.S.C. 877A (a) (1)-(3), (g) (1); 877 (a) (2); Rev. Proc. 2025-32 s. 4.37 ($211,000), s. 4.38 ($910,000 exclusion): the deemed gain above the exclusion, taxed with the year's other income")]
      | _ => [] }

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    extra := [expatFamily],
    absent := [{ oecd := .vat, why := "no federal value added or general sales tax: none of the Title 26 amending acts of 2025-01-01..2026-11-22 creates one (united-states-law; general sales taxes are state taxes, 5112)" },
               -- L033 (reviewer D4 2026-12-12): the 4200 absence ("no federal or California net wealth tax: none of the 2025-26
               -- Title 26 amendments or California chaptered statutes creates one (y2026/research/us.json)") removed: the
               -- model covers 4200 (Tennessee franchise tax on net worth, Tenn. Code Ann. § 67-4-2105), so it was false at heading level
               ],
    notes := ["US 2026: kernel 2.10.0 dated model; family statuses in UsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g =>
      Consumption.unsupported args g ++ UsGlobal.Corporate.unsupported args g ++ UsGlobal.Capital.unsupported args g
      ++ Social.unsupported args g ++ UsGlobal.Property.unsupported args g ++ Transfers.unsupported args g
      ++ UsGlobal.CorpX.unsupported args g ++ UsGlobal.States.unsupported args g ++ UsGlobal.NjRtf.unsupported g ++ UsGlobal.CityTransfer.notes g }

def model : GlobalModel := UsGlobal.model.forYear plan

-- families without a 2026 reading (grade C): LA property tax (sales tax and customs read by research reviewer H, builder 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (UsGlobal.model.families.filter plan.isUnknown).map (·.name)
  == []
#guard model.year == 2026

/-! ## PIT 2026 guards (Rev. Proc. 2025-32 values and the year boundary) -/

def hhLine (s : String) : Lean.Json := match Lean.Json.parse s with | .ok j => j | .error _ => Lean.Json.null
def f26 (s : String) (k : String) : Int := intField (pitLine26 [] (hhLine s)) k
def f25 (s : String) (k : String) : Int := intField (UsGlobal.pitLine [] (hhLine s)) k

def single80 : String := "{\"id\":\"a\",\"adults\":[{\"age\":40,\"wages\":80000}]}"
-- single, $80,000: TI 63,900 (std 16,100); Tax Table midpoint 63,925: 1,240 + 12 % × 38,000 + 22 % × 13,525 = 8,775.50
-- provenance: official-example (cited, unverified)
#guard f26 single80 "incomeTax" == 8776
-- 2025: TI 64,250, midpoint 64,275: 1,192.50 + 4,386 + 22 % × 15,800 = 9,054.50
#guard f25 single80 "incomeTax" == 9055
-- $200,000: OASDI 6.2 % × 184,500 = 11,439 + HI 2,900 (2025: 10,918 + 2,900); regular tax 17,966 + 24 % × 78,200
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 "{\"id\":\"b\",\"adults\":[{\"age\":40,\"wages\":200000}]}" "employeeSocial" == 14339
#guard f25 "{\"id\":\"b\",\"adults\":[{\"age\":40,\"wages\":200000}]}" "employeeSocial" == 13818
#guard f26 "{\"id\":\"b\",\"adults\":[{\"age\":40,\"wages\":200000}]}" "incomeTax" == 36734
-- § 170 (p): $1,500 of cash gifts, non-itemizer: $1,000 deducted (TI 42,900, midpoint 42,925: 1,240 + 12 % × 30,525)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}],\"charitable\":1500}" "incomeTax" == 4903
-- 170(p) without the (b)(1)(I) floor (RESEARCH_ERRATA 2026-11-22): $800 of gifts on AGI $60,000 deduct 800 (12 %: -96;
-- with the floor it would be 500, -60); $1,100 deduct the $1,000 cap (-120)
#guard f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}],\"charitable\":800}" "incomeTax" + 96 == f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax"
#guard f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}],\"charitable\":1100}" "incomeTax" + 120 == f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax"
#guard f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax" == 5023
#guard f25 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}],\"charitable\":1500}"  "incomeTax"
  == f25 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax"
-- married, $200,000 wages + $100,000 long-term gains: ordinary TI 167,800: 11,600 + 22 % × 67,000 = 26,340; gains
-- above the 98,900 zero band at 15 %: 15,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 "{\"id\":\"e\",\"adults\":[{\"age\":40,\"wages\":100000},{\"age\":40,\"wages\":100000}],\"married\":true,\"capitalGains\":100000}" "incomeTax" == 41340
-- head of household, $30,000, one child: EIC (table rule, 2026 parameters) 3,447, ACTC 1,612, tax 588
#guard f26 "{\"id\":\"c\",\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":5}]}" "incomeTax" == -5059
#guard f25 "{\"id\":\"c\",\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":5}]}" "incomeTax" == -4823
-- unchanged: no income
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 "{\"id\":\"z\",\"adults\":[{\"age\":40}]}" "incomeTax" == f25 "{\"id\":\"z\",\"adults\":[{\"age\":40}]}" "incomeTax"
-- the line says 2026 whatever its own year
#guard ((pitLine26 [] (hhLine single80)).getObjValD TaxKernel.K.«detail».name |>.getObjValD TaxKernel.K.«taxYear».name) == Lean.Json.num 2026

-- AMT parameters (in the copy): zero point 500,000 + 90,100 / 50 % = 680,200 (2025: 626,350 + 4 × 88,100 = 978,750)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TaxCode26.Individual.C.amtZeroPoint .single == 680200
#guard TaxCode.Individual.C.amtZeroPoint .single == 978750
-- § 199A (i): $400 minimum with QBI ≥ 1,000
#guard TaxCode26.Individual.B.qbiDeduction { filing := .single, head := { age := 40 }, qbi := 1500 } 50000 0 == 400
-- IRC199A(i)(2)(B): explicitly passive business QBI gets the ordinary20percent deduction without the active minimum.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TaxCode26.Individual.B.qbiDeduction { filing := .single, head := { age := 40 }, qbi := 1500, activeQbi := some 0 } 50000 0 == 300
#guard TaxCode26.Individual.B.qbiDeduction { filing := .single, head := { age := 40 }, qbi := 1500, activeQbi := some 1500 } 50000 0 == 400
#guard TaxCode.Individual.B.qbiDeduction { filing := .single, head := { age := 40 }, qbi := 1500 } 50000 0 == 300
-- schedules: well-formed tables (each base is the tax at the previous end)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TaxCode26.Individual.C.sched .single).Ok ∧ (TaxCode26.Individual.C.sched .mfj).Ok ∧
  (TaxCode26.Individual.C.sched .mfs).Ok ∧ (TaxCode26.Individual.C.sched .hoh).Ok

/-! ## Capital family on the 2026 PIT: $50,000 long-term gain on $30,000 wages (single) -/
def capG : CanonGlobal :=
  match parseGlobal (hhLine "{\"id\":\"k\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"k\",\"adults\":[{\"age\":40,\"wages\":30000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":70000,\"cost\":20000,\"heldMonths\":30}]}") with
  | .ok g => g | .error _ => default
def capTax (fs : List Family) : Int := ((fs.flatMap fun f => f.run [] capG []).map (·.due)).foldl (· + ·) 0
-- 2026: TI 13,900 + 50,000; 35,550 in the 0 % band (to 49,450), 14,450 × 15 % = 2,167.50
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capTax Capital.families == 2168
-- 2025: TI 14,250; 34,100 at 0 % (to 48,350), 15,900 × 15 % = 2,385
#guard capTax UsGlobal.Capital.families == 2385

end UsGlobal.Y2026

namespace UsGlobal
open TaxKernel TaxKernel.Global

/-- The United States with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end UsGlobal
