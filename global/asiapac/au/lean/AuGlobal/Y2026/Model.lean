import AuGlobal.Model
import AuGlobal.Y2026.PitLine
import AuGlobal.Y2026.Duty
import AuGlobal.Y2026.States
import AuGlobal.Y2026.Excise
import AuGlobal.Y2026.Req35TrustBadDebt
import AuGlobal.Y2027.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import AuGlobal.FamilyIds

/-!
# Australia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)

Research: `y2026/research/au.json` (federal acts: legislation.gov.au compilations in force 2025-07-01 and 2026-07-01; australia-law versions). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/au_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): 2026-27 first rate 15 % read; LITO, Medicare levy thresholds, HELP not read |
| 1200 corporate | changed family: company tax kept, withholding C |
| 5111 GST; 5121 excise | changed family: GST kept; NSW registration duty kept (builder 4); excise changed B for events in calendar 2026 (builder 6, research H6 au 1: fuel 5 windows, alcohol from 2.2.2026; tobacco from 1.3.2026 and beer/spirits from 3.8.2026 C) | `Y2026.Excise` |
| payroll, land tax, transfer duty, customs, stacked income | unknown |
| PIT (1.x) | changed (builder 3): income year 2025-26 = the 1.x p2026 (the 2025 model is 2024-25) | `Y2026.PitLine` |
| 1100 income stacked on the 1.x income tax | unknown (grade C): ITRA s 12AA / ITAA 1997 Div 119 (No. 50, 2026) not read; `Y2026.stacked26` (withStack on the 2025-26 PIT) is ready for it |
| 1200 CIT + WHT | unchanged (fifth session, reviewer D) |
| 1100 stacked CGT | unchanged law (50 % discount; Div 119 from 2027-28): rebuilt on this key's PIT (withStack) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace AuGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AuGlobal.model.families.filter fun f => ["5111 GST; 5121 excise"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Excise"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Income Tax Rates Act 1986 s 23 (30 % / 25 % base rate entity) unchanged between the compilations in force 2025-07-01 and 2026-07-01 (only the new s 12AA and endnotes differ); non-resident WHT: Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 latest version 1992-12-24 in australia-law (30 / 10 / 30 %), not touched by the TLA (Tax Reform No. 1) Act 2026 (reviewer D, A)"
  | "1100 income stacked on the 1.x income tax" => .replace AuGlobal.Y2026.stacked26
  | "5111 GST; 5121 excise" => .rework (fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Motor vehicle" then "; 2026: NSW motor vehicle registration duty unchanged (Revenue NSW page; research reviewer H errata, B; builder 4)" else "; 2026: GST Act s 9-70 (10 %) untouched: the 2025-11-01 and 2026-01-01 versions change only ss 29, 38, 93, 133, 177, 195 (australia-law)") }) ++ AuGlobal.Y2026.excise26 g })
  | "3000 payroll taxes" =>
    .same "Payroll Tax Act 2007 (NSW): 5.45%, threshold $1.2M unchanged; Victoria flag routes year-aware Social.fam0: Sch1cl1 authorised041, key2026 FY2025-26 TA $1000000 and PR50%, ordinary4.85%/regional1.2125%; FY2024-25 key2025 TA900000/PR45% retained"
  | "4100 land tax (NSW)" =>
    .same "Land Tax Act 1956 (NSW) s. 9 / Land Tax Management Act 1956: thresholds frozen at $1,075,000 / $6,571,000, rates 1.6 % / 2 % (research reviewer H errata, A; builder 4)"
  | "4400 transfer duty (NSW)" => .replace [Duty.dutyF26]
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on every pack line (58) (research errata 2026-11-22, reviewer H2, B; the 2025 tariff rules reused for 2026 events)"
  | _ => .unknown

set_option linter.unusedVariables false in
/-! ## Major bank levy (model review, 2 Dec 2026; BL-AU-03)
Major Bank Levy Act 2017 (No. 63, 2017, Authorised Version C2017A00063, legislation.gov.au). s. 4 (1): the levy is
imposed on an ADI for a quarter if its total liabilities amount for the quarter exceeds the levy threshold; s. 4 (3):
the threshold for the quarter starting on 1 July 2017 is $100 billion, indexed quarterly; s. 5 (1): the levy for the
quarter is 0.015 % of the applicable liabilities amount; s. 5 (2): that amount is the total liabilities less
Additional Tier 1 capital, deposits protected by the financial claims scheme, the lesser of derivative assets and
derivative liabilities, the exchange settlement account balance and the other amounts of s. 5 (2) (b). So the
threshold is a gate: once above it the levy is on the applicable liabilities, not on the excess. Inputs (company):
`bankTotalLiabilities` (per quarter, as reported), `bankAdditionalTier1`, `bankProtectedDeposits`,
`bankOtherExcludedLiabilities` (the remaining s. 5 (2) (b) items), `majorBankLevyThreshold` (the indexed threshold of
the quarter; when absent the $100 billion of s. 4 (3) is used, which is below the indexed figure). The year is four
equal quarters. No `bankTotalLiabilities`: no levy. -/
/-- Major Bank Levy Act 2017 s. 4 (3): "The levy threshold for the quarter starting on 1 July 2017 is $100 billion" (whole dollars). -/
def mblThreshold2017 : Int := 100000000000
/-- Major Bank Levy Act 2017 s. 5 (1): "0.015% of the applicable liabilities amount for the quarter" = 15 / 100000. -/
def mblQuarterRatePer100000 : Int := 15
def majorBankLevy : Family :=
  { name := "5000 major bank levy (Major Bank Levy Act 2017)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
      let hasK (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
      if !hasK "bankTotalLiabilities" then [] else
      let total := TaxKernel.K.«bankTotalLiabilities».int co
      let thr := if hasK "majorBankLevyThreshold" then TaxKernel.K.«majorBankLevyThreshold».int co else mblThreshold2017
      if total ≤ thr then [] else
      let appl := max (total - max (TaxKernel.K.«bankAdditionalTier1».int co) 0 - max (TaxKernel.K.«bankProtectedDeposits».int co) 0
        - max (TaxKernel.K.«bankOtherExcludedLiabilities».int co) 0) 0
      -- 0.015 % a quarter, four quarters
      let due := 4 * (mblQuarterRatePer100000 * appl / 100000)
      [flatCharge .goodsOther "Major bank levy (0.015 % of applicable liabilities a quarter)" due (base := appl)
        (statute := s!"Major Bank Levy Act 2017 ss. 4 (1), (3), 5 (1), (2): total liabilities {total} above the threshold {thr}; four quarters")] }

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => AuGlobal.Y2026.pitLine26 args c.raw) AuGlobal.Y2026.evidence,
    families := familyYear,
    extra := [AuGlobal.Y2026.States.family, majorBankLevy, AuGlobal.Property.ratesF, AuGlobal.Y2026.Req35TrustBadDebt.family],
    absent := [{ oecd := .sscEmployer, why := "Superannuation Guarantee (Administration) Act 1992 latest version 2022-02-23 in australia-law: super guarantee (12 % from 2025-26) stays a non-tax payment to private funds; no social security contributions (reviewer D, A)" }, { oecd := .estate, why := "PwC Worldwide Tax Summaries Australia, individual other taxes, last reviewed 12.10.2026: 'Australia does not have inheritance, estate or gift taxes.' (research au 11, reviewer R14, B; builder B14)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries Australia, individual other taxes, last reviewed 12.10.2026: 'Australia does not have a net wealth tax.' (research au 12, reviewer R14, B; builder B14)" }],
    notes := ["Australia 2026: kernel 2.10.0 dated model; family statuses in AuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ Duty.unsupported26 g ++ AuGlobal.Y2026.exciseNotes26 g ++ AuGlobal.Social.unsupported args g ++ AuGlobal.Y2026.States.unsupported g ++ AuGlobal.Y2026.Req35TrustBadDebt.unsupported g }

def model : GlobalModel := AuGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 GST; 5121 excise"].all fun n => (AuGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard AuGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some AuGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some AuGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard AuGlobal.model.families.all fun f => (f.name == "cross-border and time concepts (CXX)") == (f.id == some AuGlobal.FamilyIds.crossBorderAndTimeConceptsCxx)
#guard model.families.all fun f => (f.name == "cross-border and time concepts (CXX)") == (f.id == some AuGlobal.FamilyIds.crossBorderAndTimeConceptsCxx)
-- provenance: property (L057 reviewer D13: on these family lists, picking the kernel stacking family by its typed id (stackFamilyId) selects exactly the families its printed name did)
#guard AuGlobal.model.families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
#guard model.families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
#guard (AuGlobal.Stack.withStackFrozen AuGlobal.Y2026.model0_26 AuGlobal.Stack.rules).families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && (AuGlobal.model.families.filter (·.name == "5111 GST; 5121 excise")).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Excise"].any fun t => ch.tax.startsWith t)) && (AuGlobal.model.families.filter (·.name == "5111 GST; 5121 excise")).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))
end AuGlobal.Y2026

namespace AuGlobal
open TaxKernel TaxKernel.Global

/-- Australia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2027.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026, 2027]

end AuGlobal
