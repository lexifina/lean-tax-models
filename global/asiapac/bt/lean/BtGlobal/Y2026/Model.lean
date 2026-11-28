import BtGlobal.Model
import BtGlobal.Y2026.Corporate
import BtGlobal.Y2026.Capital
import BtGlobal.Y2026.Gst
import BtGlobal.Y2026.Consumption

/-!
# Bhutan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: entry 2; owner input reconstructs this plan and adds property warnings (PROPERTY_2025_2026.md); employer contribution scope (EMPLOYER_CONTRIBUTION_SCOPE.md).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 5121 Excise and green tax | changed: Excise Tax Act of Bhutan 2025 from 1.1.2026 (alcohol Nu.1200/l pure alcohol, cigarettes Nu.10/stick) | `Y2026.Consumption` |
| all other families | unknown (incomplete) |
-/

namespace BtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BtGlobal.model.families.filter fun f => ["5121 Excise and green tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["TDS on dividends (10 %)", "TDS on interest (5 %)", "Corporate income tax", "NPPF (employer 11 %)", "Land tax and building tax (0.1 % each)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 land tax and building tax (Property Tax Act 2022)" =>
    .same "Property Tax Act 2022 (land and building tax) not amended; the FY2025-26 report shows land tax collected under the same heads (wet, dry, vacant land)."
  | "4400 Property ownership transfer tax (land and buildings) (Y3)" =>
    .same "RW2: Rules on the Property Ownership Transfer Tax Act 2020, rules 5-9: land transfer tax 3 % of the sale value or the PAVA assessed value, whichever is higher; building 3 % of the sale value or assessed value (rental-value method, capitalisation 12.5 freehold) whichever is higher; vehicles 1 %. Rule 15: payable by the person specified in the sale deed; rule 16: buyer at auctions and from diplomatic bodies on the minimum reserve price; rule 17: exempt between spouse, parents and children, grandparents to grandchildren, siblings (inheritance), divorce settlement, religious bodies, and others. R18 screen of the DRC list 1.6.2025-19.11.2026: the Act and Rules not amended, so the same in 2025 and 2026. for the rule text (read), B for no change. The Property Tax Act 2022 (in force 1.1.2023) adds only annual land tax and building tax of 0.1 % of taxable value (4100)."
  | "2200 employer social contributions" =>
    .same "Regulation on Working Conditions 2022 ss.3,222-225: employer minimum 5% of monthly basic wage for covered participating private employment; commenced 1 January 2022, modelled in both 2025 and 2026. Default and btPFApplicable1/2/btPFBasic1/2 match employee-side scope and basic wage. Higher payments and public-service scheme rates remain uncomputed."
  | "5121 Excise and green tax" => .replace ((BtGlobal.Y2026.exciseFamilies26).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["TDS on dividends (10 %)", "TDS on interest (5 %)", "Corporate income tax", "NPPF (employer 11 %)", "Land tax and building tax (0.1 % each)"].any fun t => ch.tax.startsWith t) })
  | "1200 corporate income tax and withholding" => .replace BtGlobal.Y2026.Corporate.families
  | "1100 capital income (final/schedular)" => .replace BtGlobal.Y2026.Capital.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line BtGlobal.Y2026.Capital.pit26 BtGlobal.Y2026.Capital.pitEvidence26,
    families := familyYear,
    extra := BtGlobal.Y2026.Gst.families,
    absent := [{ oecd := .salesTax, why := "sales tax ceases from 1.1.2026: GST Act of Bhutan 2020 as amended by the GST (Amendment) Act 2025, Schedule II para 2 (2) (DRC consolidation 12.2025); DRC National Revenue Report FY2025-26: GST implemented on 1 January 2026 (A)" },
               { oecd := .payroll, why := "Screen: DRC uploads listing 1.6.2025-19.11.2026 (every PDF; tax legislation in it: ITA 2025, GST Act consolidations and GST (Amendment) Acts 2025, 2026, Excise Tax Act 2025 and Rules 2 ..." },
               { oecd := .wealth, why := "Screen: DRC uploads listing 1.6.2025-19.11.2026 (every PDF; tax legislation in it: ITA 2025, GST Act consolidations and GST (Amendment) Acts 2025, 2026, Excise Tax Act 2025 and Rules 2 ..." },
               { oecd := .estate, why := "Screen: DRC uploads listing 1.6.2025-19.11.2026 (every PDF; tax legislation in it: ITA 2025, GST Act consolidations and GST (Amendment) Acts 2025, 2026, Excise Tax Act 2025 and Rules 2 ..." }],
    notes := ["Bhutan 2026: kernel 2.10.0 dated model; family statuses in BtGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => BtGlobal.Y3Property8.notes26 g ++ BtGlobal.Y2026.exciseNotes26 g ++ droppedNotes args g ++ (BtGlobal.Y2026.Corporate.notes26 g ++ BtGlobal.Y2026.Capital.notes26 g ++ BtGlobal.Y2026.Gst.notes26 g) ++ BtGlobal.Property.unsupported args g ++ BtGlobal.Social.unsupported args g }

def model : GlobalModel := BtGlobal.model.forYear plan

#guard (BtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

#guard (plan.extra.map (·.name)) == ["5111 Goods and services tax (from 1.1.2026)"]
#guard (plan.absent.map (·.oecd.code)).contains "5112"

end BtGlobal.Y2026

namespace BtGlobal
open TaxKernel TaxKernel.Global

/-- Bhutan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BtGlobal
