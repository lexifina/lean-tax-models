import AuGlobal.Model
import AuGlobal.Y2026.PitLine
import AuGlobal.Y2026.Duty
import AuGlobal.Y2026.States
import AuGlobal.Y2026.Excise
import AuGlobal.Y2026.Req35TrustBadDebt
import AuGlobal.Y2027.Model

/-!
# Australia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)

Research: (federal acts: legislation.gov.au compilations in force 2025-07-01 and 2026-07-01; australia-law versions).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete): 2026-27 first rate 15 % read; LITO, Medicare levy thresholds, HELP not read |
| 1200 corporate | changed family: company tax kept, withholding C |
| 5111 GST; 5121 excise | changed family: GST kept; NSW registration duty; excise changed B for events in calendar 2026 (au 1: fuel 5 windows, alcohol from 2.2.2026; tobacco from 1.3.2026 and beer/spirits from 3.8.2026 C) | `Y2026.Excise` |
| payroll, land tax, transfer duty, customs, stacked income | unknown |
| PIT (1.x) | changed: income year 2025-26 = the 1.x p2026 (the 2025 model is 2024-25) | `Y2026.PitLine` |
| 1100 income stacked on the 1.x income tax | unknown (incomplete): ITRA s 12AA / ITAA 1997 Div 119 (No. 50, 2026) not read; `Y2026.stacked26` (withStack on the 2025-26 PIT) is ready for it |
| 1200 CIT + WHT | unchanged (fifth session) |
| 1100 stacked CGT | unchanged law (50 % discount; Div 119 from 2027-28): rebuilt on this key's PIT (withStack) |
-/

namespace AuGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AuGlobal.model.families.filter fun f => ["5111 GST; 5121 excise"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Excise"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Income Tax Rates Act 1986 s 23 (30 % / 25 % base rate entity) unchanged between the compilations in force 2025-07-01 and 2026-07-01 (only the new s 12AA and endnotes differ); non-resident WHT: Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 latest version 1992-12-24 in australia-law (30 / 10 / 30 %), not touched by the TLA (Tax Reform No. 1) Act 2026"
  | "1100 income stacked on the 1.x income tax" => .replace AuGlobal.Y2026.stacked26
  | "5111 GST; 5121 excise" => .replace ((AuGlobal.model.families.filter (·.name == "5111 GST; 5121 excise")).map fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => !(["Excise"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Motor vehicle" then "; 2026: NSW motor vehicle registration duty unchanged (Revenue NSW page; B)" else "; 2026: GST Act s 9-70 (10 %) untouched: the 2025-11-01 and 2026-01-01 versions change only ss 29, 38, 93, 133, 177, 195 (australia-law)") }) ++ AuGlobal.Y2026.excise26 g })
  | "3000 payroll taxes" =>
    .same "Payroll Tax Act 2007 (NSW): 5.45%, threshold $1.2M unchanged; Victoria flag routes year-aware Social.fam0: Sch1cl1 authorised041, key2026 FY2025-26 TA $1000000 and PR50%, ordinary4.85%/regional1.2125%; FY2024-25 key2025 TA900000/PR45% retained"
  | "4100 land tax (NSW)" =>
    .same "Land Tax Act 1956 (NSW) s. 9 / Land Tax Management Act 1956: thresholds frozen at $1,075,000 / $6,571,000, rates 1.6 % / 2 % (A)"
  | "4400 transfer duty (NSW)" => .replace [Duty.dutyF26]
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on every pack line (58) (research errata 2026-11-22, B; the 2025 tariff rules reused for 2026 events)"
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
def majorBankLevy : Family :=
  { name := "5000 major bank levy (Major Bank Levy Act 2017)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := match g.raw.getObjVal? "company" with | .ok j => j | _ => Lean.Json.null
      let hasK (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
      if !hasK "bankTotalLiabilities" then [] else
      let total := intField co "bankTotalLiabilities"
      let thr := if hasK "majorBankLevyThreshold" then intField co "majorBankLevyThreshold" else 100000000000
      if total ≤ thr then [] else
      let appl := max (total - max (intField co "bankAdditionalTier1") 0 - max (intField co "bankProtectedDeposits") 0
        - max (intField co "bankOtherExcludedLiabilities") 0) 0
      -- 0.015 % a quarter, four quarters
      let due := 4 * (15 * appl / 100000)
      [flatCharge .goodsOther "Major bank levy (0.015 % of applicable liabilities a quarter)" due (base := appl)
        (statute := s!"Major Bank Levy Act 2017 ss. 4 (1), (3), 5 (1), (2): total liabilities {total} above the threshold {thr}; four quarters")] }

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => AuGlobal.Y2026.pitLine26 args c.raw) AuGlobal.Y2026.evidence,
    families := familyYear,
    extra := [AuGlobal.Y2026.States.family, majorBankLevy, AuGlobal.Property.ratesF, AuGlobal.Y2026.Req35TrustBadDebt.family],
    absent := [{ oecd := .sscEmployer, why := "Superannuation Guarantee (Administration) Act 1992 latest version 2022-02-23 in australia-law: super guarantee (12 % from 2025-26) stays a non-tax payment to private funds; no social security contributions" }, { oecd := .estate, why := "PwC Worldwide Tax Summaries Australia, individual other taxes, last reviewed 12.10.2026: 'Australia does not have inheritance, estate or gift taxes.' (B)" }, { oecd := .wealth, why := "PwC Worldwide Tax Summaries Australia, individual other taxes, last reviewed 12.10.2026: 'Australia does not have a net wealth tax.' (B)" }],
    notes := ["Australia 2026: kernel 2.10.0 dated model; family statuses in AuGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ Duty.unsupported26 g ++ AuGlobal.Y2026.exciseNotes26 g ++ AuGlobal.Social.unsupported args g ++ AuGlobal.Y2026.States.unsupported g ++ AuGlobal.Y2026.Req35TrustBadDebt.unsupported g }

def model : GlobalModel := AuGlobal.model.forYear plan

#guard (AuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end AuGlobal.Y2026

namespace AuGlobal
open TaxKernel TaxKernel.Global

/-- Australia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2027.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026, 2027]

end AuGlobal
