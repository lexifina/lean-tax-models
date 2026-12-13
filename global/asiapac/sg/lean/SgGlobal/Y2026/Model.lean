import SgGlobal.Model
import SgGlobal.Y2026.PitLine
import SgGlobal.Y2026.Consumption
import SgGlobal.FamilyIds
import SgGlobal.ChargeIds

/-!
# Singapore: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sg.json` (pit; every other entry unknown) and the CPF Board table from 1 Jan 2026. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: CPF OW ceiling $8,000, 55-60 18 %, 60-65 12.5 % (copy SgTax26, build/b3/sg_patch26.py); schedule unchanged | `Y2026.PitLine` |
| every other family | unknown (research unknown) |
| 1200 CIT 17 % | unchanged (B); non-resident WHT filtered out (C) |
| 5111 GST 9 %, 5121 excise | GST unchanged (B); road tax kept (sgRoad26, B); excise changed B (builder 6, research H6 sg 1: tobacco +20 % from 12.2.2026; `Y2026.Consumption`) |
| 4100 property tax, 4400 BSD/ABSD | unchanged (B) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace SgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SgGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Excise duty"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

def sgWht26 : String := "IRAS withholding-tax page (18.11.2025) rates for non-residents as for 2025, no 2026 change found (reviewer H6, B)"
def sgRoad26 : String := "LTA road-tax page of 30.10.2026: car and EV road-tax bands as for 2025 (reviewer H6, B)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 recurrent taxes on immovable property" =>
    .same "IRAS property tax rates page (Nov 2026): non-residential 10 % of annual value (reviewer D, official secondary: B)"
  | "4400 buyer's stamp duty" =>
    .same "IRAS BSD page (Nov 2026): residential bands 1-6 % from 15 Feb 2023, no later change; ABSD profile rates of 27 Apr 2023 (reviewer D, official secondary: B)"
  | "1200 corporate income tax and withholding" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Withholding" then "; 2026: " ++ sgWht26 else "; 2026: Income Tax Act 1947 s. 43 (1) flat 17 % per IRAS CIT page (Nov 2026; reviewer D, official secondary: B); no YA 2027 rebate on the page (the YA 2025/2026 rebates are not modelled, as in 2025)" } })
  | "5111 GST; 5121 excise duties" => .rework (fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => !([SgGlobal.ChargeIds.ExciseDutyAutomotiveDiesel, SgGlobal.ChargeIds.ExciseDutyBeediesHs24022010, SgGlobal.ChargeIds.ExciseDutyBeer, SgGlobal.ChargeIds.ExciseDutyCigarettes, SgGlobal.ChargeIds.ExciseDutyCigarsAndTobaccoByWeight, SgGlobal.ChargeIds.ExciseDutyMotorSpiritRon9097, SgGlobal.ChargeIds.ExciseDutyMotorSpiritRon97, SgGlobal.ChargeIds.ExciseDutyNaturalGasUsedAsMotorFuel, SgGlobal.ChargeIds.ExciseDutySpirits, SgGlobal.ChargeIds.ExciseDutyTobaccoHSWeightClass, SgGlobal.ChargeIds.ExciseDutyUnmanufacturedTobaccoHs2401105, SgGlobal.ChargeIds.ExciseDutyWine].any ch.isId)).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Road tax" then "; 2026: " ++ sgRoad26 else "; 2026: GST 9 % (IRAS 'Prevailing GST rate', Nov 2026: the rate since 1 Jan 2024; reviewer D, official secondary: B)" }) ++ SgGlobal.Y2026.excise26 g })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on all 155 pack lines (research errata 2026-11-22, reviewer H2, B; the 2025 tariff rules reused for 2026 events)"
  | "2200 CPF employer contribution" =>
    .same "CPF Act1953 FirstSchedule; employer charge computed by the 2026 PIT adapter using CPFBoardTable1 from1Jan2026, https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf"
  | "3000 skills development levy" =>
    .same "Skills Development Levy Act version as at 6.1.2026 unchanged (reviewer H6, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (SgGlobal.Y2026.k26.computeWith args c).toJson) SgGlobal.Y2026.evidence,
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC Worldwide Tax Summaries singapore, last reviewed 2 July 2026 (research/src/sg/r14/pwc_*.html), individual other taxes: \"Estate duty has been abolished for deaths occurring on or after 15 Febru ... (builder B13)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries singapore, last reviewed 2 July 2026 (research/src/sg/r14/pwc_*.html), individual other taxes: \"There are no net wealth or net worth taxes in Singapore.\" Grade B. (builder B13)" }],
    notes := ["Singapore 2026: kernel 2.10.0 dated model; family statuses in SgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

/-- MediSave contribution of a self-employed person (2 Dec 2026). Central Provident Fund Board, «Table 1: MediSave
Contribution Rates for SEPs (Non-Pensioners) – Applicable for 2026» (cpf.gov.sg, MARates2026.pdf): by «Age as at
1 January» and «Net Trade Income»: «Above $6,000 to $12,000» 4.00 % / 4.50 % / 5.00 % / 5.25 % (below 35, 35 to below
45, 45 to below 50, 50 and above); «Above $12,000 to $18,000» phased in by «[480+0.1600(NTI-12000)]» / «[540+0.1800
(NTI-12000)]» / «[600+0.2000(NTI-12000)]» / «[630+0.2100(NTI-12000)]»; «Above $18,000» 8.00 % «(Maximum $7,680)» /
9.00 % «(Maximum $8,640)» / 10.00 % «(Maximum $9,600)» / 10.50 % «(Maximum $10,080)». With r the full rate, the three
bands are r/2 of the income, r (2 NTI - 18,000) and r of the income up to 96,000. `selfEmployment` is read as the net
trade income of the year; whole dollars. The pensioner table (Table 2) is not applied. -/
def medisave26 (age nti : Int) : Int := SgTax26.medisave26 age nti

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard medisave26 30 6000 == 0 ∧ medisave26 30 12000 == 480 ∧ medisave26 30 18000 == 1440 ∧ medisave26 30 200000 == 7680
#guard medisave26 40 15000 == 1080 ∧ medisave26 47 96000 == 9600 ∧ medisave26 60 12000 == 630 ∧ medisave26 60 500000 == 10080

/-- One charge per self-employed adult who is a Singapore citizen or permanent resident (an adult stated `foreigner`
pays none, as for the employee contributions). -/
def medisaveFamily26 : Family :=
  { name := "2300 MediSave contribution of self-employed persons", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let foreigner := ((adultsJ.getD i Lean.Json.null).getObjValAs? Bool "foreigner").toOption.getD false
        let age : Int := a.age
        let due := medisave26 age a.selfEmployment
        if foreigner || due == 0 then none else
        some (charge .sscSelf "MediSave contribution of a self-employed person" a.selfEmployment id (fun _ => due)
          (event := s!"adult {i + 1}: net trade income of the year") (level := .social)
          (statute := "Central Provident Fund Act 1953 (contributions of self-employed persons); CPF Board Table 1, MediSave Contribution Rates for SEPs (Non-Pensioners), applicable for 2026: by age at 1 January and net trade income, at most 8 % to 10.5 % of 96,000")) }

def model : GlobalModel :=
  { SgGlobal.model.forYear plan with
    families := (SgGlobal.model.forYear plan).families ++ [medisaveFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 corporate income tax and withholding", "5111 GST; 5121 excise duties"].all fun n => (SgGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard SgGlobal.model.families.all fun f => (f.name == "4400 buyer's stamp duty") == (f.id == some SgGlobal.FamilyIds.fam4400BuyerSStampDuty)
#guard model.families.all fun f => (f.name == "4400 buyer's stamp duty") == (f.id == some SgGlobal.FamilyIds.fam4400BuyerSStampDuty)
end SgGlobal.Y2026

namespace SgGlobal
open TaxKernel TaxKernel.Global

/-- Singapore with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SgGlobal
