import UkGlobal.Model
import UkGlobal.Y2024.Model
import UkGlobal.Y2026.PitLine
import UkGlobal.Y2026.Req04Hicbc
import UkGlobal.Y2026.Consumption
import UkGlobal.Y2026.Capital
import UkGlobal.Y2026.CapitalIncome
import UkGlobal.Y2026.Other
import UkGlobal.Y2026.Req06VedNonCar
import UkGlobal.Y2026.Req50Vct266
import UkGlobal.Y2026.Property
import UkGlobal.Req07LbttLease
import TaxKernel.Keys
import UkGlobal.FamilyIds

/-!
# United Kingdom: tax year 2026 (= 2026-27; kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/uk.json` (Finance Act 2026, ukpga/2026/11, in united-kingdom-law; HMRC rates pages
2026-27). Ledger rows: `y2026/ledger/CHANGES.jsonl` (cc uk).

| 2025 family | 2026 | evidence |
|---|---|---|
| PIT (1.x, `ofLine`) | changed: `pitLine26` (the 1.x copy with `p2026`) | `pitEvidence` |
| 5111 VAT, 5121 tobacco and alcohol duty | changed: `Y2026.Consumption` (dated 1.2.2026, 1.10.2026) | FA 2026 ss. 89-91 |
| 1200 Corporation tax (+ interest/royalty withholding) | unchanged | FA 2025 / FA 2026 ss. 11-12 |
| 1200 Income tax deducted at source (dividends, services) | unchanged | ITA 2007 Part 15 |
| 1100 CGT on disposals | changed: stacked on the 2026-27 PIT | `Y2026.Capital` |
| 2200/3000 employer contributions | unchanged | SSCBA s. 9; HMRC 2026-27 |
| 4400 transfer duties | unchanged | FA 2003 s. 55 (2026 text) |
| 4100 council tax and business rates | unknown (grade C) | 2026-27 bands and multipliers not read |
| 4300 inheritance tax | unchanged | IHTA s. 7, Sch. 1 (FA 2026 s. 72 freeze) |
| 5200 Vehicle excise duty | changed (builder 2) | `Y2026.Other`: FA 2026 s. 92 tables (1GC, 1B), £200 / £640 / £230 / £375 |
-/

namespace UkGlobal.Y2026
open TaxKernel TaxKernel.Global

def pitEvidence : String :=
  "2026-27: FA 2026 ss. 1-4 (income tax charged; basic, higher, additional rates 20/40/45 %; dividend ordinary and upper rates 10.75 % / 35.75 %, additional 39.35 %; personal allowance £12,570, basic rate limit £37,700 frozen); HMRC rates and allowances 2026-27 (blind person's allowance £3,250, married couple's allowance £11,700 / £4,530, child benefit £27.05 / £17.90, Class 2 £3.65, small profits threshold £7,105; NI and Class 4 limits unchanged); ITEPA 2003 s. 681H(3) (53 child benefit weeks); MCA 2026-27 £11,700 / £4,530, income limit £39,200 (S.I. 2026/38); Scottish 2026-27 rates not read (noted in the line)"

def ev (s : String) : String := s ++ " (y2026/research/uk.json; united-kingdom-law: FA 2026 ukpga/2026/11 as enacted 2026-03-18)"

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 VAT, 5121 tobacco and alcohol duty" => .replace Consumption.families
  | "1200 Corporation tax" =>
    .same (ev "CTA 2010 ss. 3, 18A-18D (25 %, 19 %, marginal relief 3/200) for FY 2026 charged by FA 2025, FA 2026 ss. 11-12 charge FY 2027 alike; ITA 2007 ss. 874, 906 at the basic rate (20 %, FA 2026 s. 2): unchanged")
  | "1200 Income tax deducted at source (dividends, services) (pass 8)" =>
    .same (ev "ITA 2007 Part 15 rates not amended by FA 2026 (s. 42 abolishes the non-residents' notional tax credit, not a withholding rate): unchanged")
  | "1100 CGT on disposals" => .replace Capital.families
  | "1100 capital income (incomes[] records, stacked on the 1.x model)" => .replace CapitalIncome.families
  | "2200/3000 employer contributions" =>
    .same (ev "SSCBA 1992 s. 9 (2) 15 %, SI 2001/1004 reg. 10 secondary threshold £96 a week (£5,000 a year), as on HMRC's 2026-27 employer rates page; no 2025-26 act amends s. 9 (text current at 2026-07-08): unchanged")
  | "4400 transfer duties" =>
    .same (ev "FA 2003 s. 55 Tables A and B, Sch. 4ZA, 6ZA, 9A in the text current at 2026-05-01 (thresholds of April 2025); FA 2026 has no SDLT section: unchanged")
  | "4300 inheritance tax" =>
    .same (ev "IHTA 1984 s. 7, Sch. 1 (£325,000, 40 %) frozen (FA 2026 s. 72); FA 2026 s. 65, Sch. 12 limit APR/BPR from 6.4.2026 (reliefs not modelled, as in 2025): unchanged for the modelled charge")
  | "5200 Vehicle excise duty (pass 9)" => .replace Other.families
  | "5120 Insurance Premium Tax" =>
    .same "Finance Act 1994 ss. 48, 50-52: 12 % standard and 20 % higher rates; GOV.UK Insurance Premium Tax rates page (current 2026)"
  | "4100 council tax and business rates" => .replace Property.families
  | "5121 hydrocarbon oil duty" =>
    .same "52.95p a litre all of 2026: S.I. 2026/164 art. 3 as amended by S.I. 2026/555 art. 2 (rebate to 31.12.2026; HMRC Amended Fuel Duty rates 2026 to 2027, 22.5.2026) (research reviewer I, A; builder 5)"
  | _ => .unknown

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    extra := [UkGlobal.Y2026.Hicbc.family],
    absent := [{ oecd := .wealth, why := "no net wealth tax: Finance Act 2026 (contents read) creates none (grade B)" },
               { oecd := .other, why := "no 6000 tax: Finance Act 2026 creates vaping products duty (5121) and CBAM (from 2027), no tax under heading 6000 (grade B)" }],
    notes := ["UK 2026 (= 2026-27): kernel 2.10.0 dated model; family statuses in UkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g =>
      UkGlobal.base.unsupported args g ++ Consumption.unsupported args g ++ UkGlobal.Corporate.unsupported args g
      ++ UkGlobal.Capital.unsupported args g ++ UkGlobal.Social.unsupported args g
      ++ Property.unsupported26 args g ++ UkGlobal.Transfers.unsupported args g ++ Req06VedNonCar.filterOtherNotes g Other.ved26 (Other.unsupported args g) ++ Req06VedNonCar.unsupported args g }

/-- Employer contributions and apprenticeship levy for2026-27. FA2016 ss99-100 current26November2026: "The amount of the levy allowance is £15,000"; "the relevant percentage is0.5%". HMRC2026-27 table confirms both figures; employer payroll remains the full annualClass1bill input. -/
def model : GlobalModel :=
  let m := UkGlobal.model.forYear plan
  { m with families := (m.families.map fun f =>
      if (f.id == some UkGlobal.FamilyIds.fam22003000EmployerContributions) then { f with
        covers := [.sscEmployer, .payroll]
        run := fun a g p => f.run a g p ++ (if g.entity != .company then [] else
          ((UkGlobal.model.families.flatMap fun old => old.run a { g with year := 2025 } p).filter fun ch => ch.oecd == .payroll).map fun ch =>
            { ch with statute := ch.statute ++ "; Finance Act2016 ss99(5)-(6),100, consolidated26November2026; HMRC2026-27 employer rates: levy0.5% and standardallowance15000 confirmed. AnnualClass1earningsbill and standalone/full-or-zero allocation convention retained; partialconnected-group allocations notmodelled." }) } else f) ++ [UkGlobal.Req07LbttLease.family, Req06VedNonCar.family, Req50Vct266.family] }

-- provenance: official-example (cited, unverified)
#guard (UkGlobal.model.families.filter plan.isUnknown).map (·.name)
  == []
#guard model.year == 2026

/-! ## PIT 2026-27 guards -/

def hhLine (s : String) : Lean.Json := match Lean.Json.parse s with | .ok j => j | .error _ => Lean.Json.null
def f26 (s : String) (k : String) : Int := intField (pitLine26 [] (hhLine s)) k
def f25 (s : String) (k : String) : Int := intField (UkGlobal.pitLine [] (hhLine s)) k

-- dividends of £20,000 on £50,000 wages: the personal allowance goes first against the dividends (ITA 2007 s. 25:
-- £270 of it), so £270 more wages are taxed at 20 % (54) and 19,230 of dividends at the upper rate after the £500
-- nil rate: 2026-27 35.75 % = 6,874.73 (+54 = 6,929); 2025-26 33.75 % = 6,490.13 (+54 = 6,544)
def divHh : String := "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":50000}],\"dividends\":20000}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 divHh "incomeTax" - f26 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":50000}]}" "incomeTax" == 6929
#guard f25 divHh "incomeTax" - f25 "{\"id\":\"d\",\"adults\":[{\"age\":40,\"wages\":50000}]}" "incomeTax" == 6544
-- wages only: nothing changed (bands, rates and NI frozen)
#guard f26 "{\"id\":\"w\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax" == f25 "{\"id\":\"w\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "incomeTax"
#guard f26 "{\"id\":\"w\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "employeeSocial" == f25 "{\"id\":\"w\",\"adults\":[{\"age\":40,\"wages\":60000}]}" "employeeSocial"
-- the year: 2026-27
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pitLine26 [] (hhLine divHh)).getObjValD TaxKernel.K.«detail».name |>.getObjValD TaxKernel.K.«taxYear».name) == Lean.Json.str "2026-27"
-- child benefit: one child, 53 weeks × £27.05 = £1,433.65 (2025-26: 52 × £26.05 = £1,354.60)
#guard UkTax26.childBenefit UkTax26.p2026 [6] == 143365
#guard UkTax.childBenefit UkTax.p2025 [6] == 135460

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard UkGlobal.model.families.all fun f => (f.name == "1100 CGT on disposals") == (f.id == some UkGlobal.FamilyIds.fam1100CgtOnDisposals)
#guard model.families.all fun f => (f.name == "1100 CGT on disposals") == (f.id == some UkGlobal.FamilyIds.fam1100CgtOnDisposals)
#guard UkGlobal.model.families.all fun f => (f.name == "1100 capital income (incomes[] records, stacked on the 1.x model)") == (f.id == some UkGlobal.FamilyIds.fam1100CapitalIncomeIncomesRecordsStacke)
#guard model.families.all fun f => (f.name == "1100 capital income (incomes[] records, stacked on the 1.x model)") == (f.id == some UkGlobal.FamilyIds.fam1100CapitalIncomeIncomesRecordsStacke)
#guard UkGlobal.model.families.all fun f => (f.name == "1200 Corporation tax") == (f.id == some UkGlobal.FamilyIds.fam1200CorporationTax)
#guard model.families.all fun f => (f.name == "1200 Corporation tax") == (f.id == some UkGlobal.FamilyIds.fam1200CorporationTax)
#guard UkGlobal.model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some UkGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some UkGlobal.FamilyIds.fam22003000EmployerContributions)
#guard UkGlobal.model.families.all fun f => (f.name == "4100 council tax and business rates") == (f.id == some UkGlobal.FamilyIds.fam4100CouncilTaxAndBusinessRates)
#guard model.families.all fun f => (f.name == "4100 council tax and business rates") == (f.id == some UkGlobal.FamilyIds.fam4100CouncilTaxAndBusinessRates)
#guard UkGlobal.model.families.all fun f => (f.name == "4300 inheritance tax") == (f.id == some UkGlobal.FamilyIds.fam4300InheritanceTax)
#guard model.families.all fun f => (f.name == "4300 inheritance tax") == (f.id == some UkGlobal.FamilyIds.fam4300InheritanceTax)
#guard UkGlobal.model.families.all fun f => (f.name == "4400 transfer duties") == (f.id == some UkGlobal.FamilyIds.fam4400TransferDuties)
#guard model.families.all fun f => (f.name == "4400 transfer duties") == (f.id == some UkGlobal.FamilyIds.fam4400TransferDuties)
#guard UkGlobal.model.families.all fun f => (f.name == "5121 hydrocarbon oil duty") == (f.id == some UkGlobal.FamilyIds.fam5121HydrocarbonOilDuty)
#guard model.families.all fun f => (f.name == "5121 hydrocarbon oil duty") == (f.id == some UkGlobal.FamilyIds.fam5121HydrocarbonOilDuty)
#guard UkGlobal.model.families.all fun f => (f.name == "5111 VAT, 5121 tobacco and alcohol duty") == (f.id == some UkGlobal.FamilyIds.fam5111Vat5121TobaccoAndAlcoholDuty)
#guard model.families.all fun f => (f.name == "5111 VAT, 5121 tobacco and alcohol duty") == (f.id == some UkGlobal.FamilyIds.fam5111Vat5121TobaccoAndAlcoholDuty)
end UkGlobal.Y2026

namespace UkGlobal
open TaxKernel TaxKernel.Global

/-- The United Kingdom with its tax years: 2024 (= 2024-25, PIT only; QA fix 2026-11-22), 2025 (= 2025-26, the released
model, unchanged) and 2026 (= 2026-27). -/
def dated : DatedModel := { base := model, years := [Y2024.model, Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2024, 2025, 2026]

end UkGlobal
