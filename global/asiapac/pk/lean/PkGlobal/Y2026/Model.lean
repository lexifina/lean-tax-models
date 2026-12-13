import PkGlobal.Model
import PkGlobal.Y2026.Corporate
import PkGlobal.Y2026.Super
import PkGlobal.Y2026.Pit
import PkGlobal.Y2026.Social
import PkGlobal.Y2026.Req74BonusSharesCgt
import PkGlobal.ChargeIds

/-!
# Pakistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/pk.json` (pakistan-law consolidation; Finance Act 2026, tax year 2027). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/pk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (builder 3): tax year 2027 salaried table (Finance Act 2026); surcharge, super tax, s. 5, s. 7B kept (B) | `Y2026.Pit` |
| all families | unknown (grade C): research unknown; CIT banking 42 % from TY 2027 not encoded (other rates not stated) |
| 1200 companies | changed: banks 42 % (tax year 2027); 20 / 29 % kept; super tax s. 4C C | `Y2026.Corporate` |
| 1100 advance tax 236C / 236K | changed: 2.75 % / 1.25 % from 2026-07-01 | `Y2026.Corporate` |
| 1100 dividends 15 % | unchanged (A) |
| 5111 sales tax 18 % | unchanged (B); FED cigarettes filtered out (C) |
| 2200 EOBI | changed (B, flagged): Rs 40,700 minimum wage, builder B3 (Y2026/Social.lean) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace PkGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PkGlobal.model.families.filter fun f => ["5111 Sales tax on goods (federal)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Federal excise duty"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"


def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" =>
    .same "ITO 2001 s. 5, First Schedule Part I Division III (b) 15 % (last substituted by FA 2025) as in the pakistan-law FBR consolidation of 30-06-2026 carrying the Finance Act 2026 footnotes (reviewer D, A)"
  | "1200 corporate income tax and withholding" => .replace (PkGlobal.Y2026.corporateFamilies26 ++ [PkGlobal.Y2026.Super.family])
  | "1100 advance tax on immovable property (ITO ss. 236C, 236K)" => .replace PkGlobal.Y2026.propertyFamilies26
  | "5111 Sales tax on goods (federal)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => if ([PkGlobal.ChargeIds.FederalExciseDutyCigarettes].any ch.isId) then { ch with statute := ch.statute ++ "; 2026: FED Act 2005 First Schedule Table I S. Nos. 9-10 Rs 16,500 / Rs 5,050 per 1000 (threshold Rs 12,500), FBR consolidation to 30-06-2026 carrying the Finance Act 2026 amendments (pakistan-law 2844959b4c5c; reviewer M, A)" } else { ch with statute := ch.statute ++ "; 2026: Sales Tax Act 1990 s. 3 (1) 18 % (pakistan-law FBR consolidation of 30-06-2026: no Finance Act 2026 footnote on the rate; reviewer D, B)" } })
  | "2200 EOBI (employer)" => .replace [PkGlobal.Y2026.Social.eobiF26]
  | "1100 Tax on capital gains on listed securities (s. 37A) (reviewer K4)" => .same "NEEDS25 (reviewer RW2): RW2: both years from PwC Pakistan: the 2025 capture (reviewed 4.8.2025, research/src/pk/r21/pwc25_individual_income-determination.txt) and the 2026 page (reviewed 24.8.2026, after Finance Act 2026). Interest of an individual (total up to PKR 5 m a year) is final tax at 20 % from a bank or financial institution and 15 % from others; above PKR 5 m slab rates. Listed securities acquired on or after 1.7.2024: 15 % for an active taxpayer (otherwise slab rates, minimum 15 %); acquired 1.7.2022 to 30.6.2024: 15 / 12.5 / 10 / 7.5 / 5 / 2.5 / 0 % by years held (under 1, 1-2, 2-3, 3-4, 4-5, 5-6, over 6); acquired on or before 30.6.2022: 12.5 %; before 1.7.2013: 0 %. These are unchanged by the Finance Act 2026 apart from the debt-securities rate (15 % to 20 % from 1.7.2026, param kept from the earlier row). Same in the 2025 and 2026 fiscal years. (reviewer K4)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    extra := [PkGlobal.Y2026.Req74BonusSharesCgt.family],
    absent := [{ oecd := .estate, why := "PwC WWTS Pakistan, individual other taxes, reviewed 24.8.2026: \"There are no inheritance, estate, or gift taxes in Pakistan.\" Finance Act 2026 adds none (significant developments page). (builder B15)" }, { oecd := .wealth, why := "Wealth Tax Act 1963 repealed in 2001 (Finance Act 2001); not revived by the Finance Act 2026, which also omits ITO s. 7E (pakistan-law consolidation 30-06-2026; reviewer D, A)" }],
    notes := ["Pakistan 2026: kernel 2.10.0 dated model; family statuses in PkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => PkGlobal.GiftReceipts.notes g ++ PkGlobal.Y2026.Super.notes g ++ PkGlobal.Corporate.minimum113Notes g ++ PkGlobal.K4Attr1.notes26 g ++ PkGlobal.Y2026.Req74BonusSharesCgt.unsupported g /- ITO s. 4C/Division IIB: current company rates and income limitations are reported by Super.notes. -/ ++ (if g.entity == .company && g.company.dividendsReceived > 0 && g.company.participationBp ≥ 10000 then ["Inter-corporate dividend exemption (ITO 2001 Second Schedule Part I clause (103A), s. 59AA) assumes locally incorporated companies in a 100% owned group that irrevocably opted for group taxation, hold SECP group designation, and filed the group return"] else []) }

def model : GlobalModel := PkGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PkGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 Sales tax on goods (federal)"].all fun n => (PkGlobal.model.families.filter (·.name == n)).length == 1
end PkGlobal.Y2026

namespace PkGlobal
open TaxKernel TaxKernel.Global

/-- Pakistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PkGlobal
