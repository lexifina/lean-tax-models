import BbGlobal.Model
import BbGlobal.Y2026.Social
import TaxKernel.Global2
import BbGlobal.Y2026.PitLine

/-!
# Barbados: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bb.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bb_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B, BRA policy note) | Y2026/PitLine.lean, Y2026/Pit/ |
| CIT | unchanged (B) | |
| VAT | C (threshold $350,000 from 1.10.2026 not dated) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace BbGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BbGlobal.model.families.filter fun f => ["1200 Corporation tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["NIS, levies and Health Service Contribution (employer)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

open AmerCommon in
/-- BB 0 (builder Z3): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026 income tax with the stacked income less without it. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((BbTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Income Tax Act Cap. 73 rates 11.5 % / 27.5 % from the income year 2026 (BRA policy note; research bb 0, reviewer R9, B): the stacked tax follows the 2026 PIT (builder Z3)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporation tax" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: List of 2026 budget measures (reviewer R9, secondary): EY \"Key Measures\" of the Budgetary Proposals 16.3.2026: PIT 12.5/28.5 % -> 11.5/27.5 % for income year 2026; pensioner allowance $75,000, reverse tax credit $1,700 and CIC limit $50,000 from income year 2025; EV battery deduction; (research B; builder B12)" else "; 2026: Income Tax (Amendment and Validation) Act 2024-15 s. 6 (read for the 2025 model from bra.gov.bb, 2026-11-21): 9 % for income years from 2024; research bb.json: 9 % in 2026 (B)") } })
  | "4400 Property transfer tax and stamp duty on the sale of real property (reviewer Y2)" => .same "NEEDS25 (reviewer RW2): RW2: the seller (vendor) pays the property transfer tax and the stamp duty (Withers, reviewed 1.2.2022: \"Transfer taxes and stamp duty are paid by the seller\"; Property Transfer Tax Act Cap. 84A taxes the transferor). Rates 2.5 % over BBD 150,000 with a building; stamp duty 1 %. No 2026 measure (Budget 2026 lists screened). Model: transfers[].price with payer = seller; buyer owes nothing under these two taxes. Grade B (secondary, 2022). (reviewer Y2)"
  | "2300 Self-employed National Insurance, levies and Health Service Contribution (reviewer Y2)" => .replace [BbGlobal.Y2Wages5.family26]
  | "2200 NIS employer (private sector R)" =>
    .replace [BbGlobal.Y2026.Social.sscF26]
  | "4100 Land tax (improved value) (reviewer Z3)" => .replace [BbGlobal.Z3Property7.family26]
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "BRA policy note (official, not the enacting Act): income year 2026 rates 11.5 % / 27.5 % (12.5 / 28.5 % before), bands and the $25,000 allowance unchanged (B); 1.x copy BbGlobal/Y2026/Pit (build/b2/bb_patch26.py); NIS employee rates and ceiling 2026 not read (C)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "List of 2026 budget measures (reviewer R9, secondary): EY \"Key Measures\" of the Budgetary Proposals 16.3.2026: PIT 12.5/28.5 % -> 11.5/27.5 % for income year 2026; pensioner allowance $75,000, revers ... (builder B12)" }],
    notes := ["Barbados 2026: kernel 2.10.0 dated model; family statuses in BbGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BbGlobal.Z3Property7.notes26 g ++ BbGlobal.Y2Wages5.notes26 g ++ BbGlobal.Y2Property16.notes26 g ++ [] ++ droppedNotes args g ++ (BbGlobal.Y2026.Social.notes26 g) }

/-- Withholding tax on dividends of a resident individual (2 Dec 2026). Income Tax Act Cap. 73 s. 65 (4A): «Every
resident company shall withhold or deduct an amount equal to 12.5 per cent thereof from any amount paid by it as
dividends, other than preference dividends, to a resident individual»; Income Tax (Amendment) Act, 2020-10 s. 9 (a):
«in subsection (4A) by deleting the words "12.5 per cent" and substituting the words "15 per cent"»; s. 48C: the tax
so withheld «is payment in full of the tax in respect of the income represented by the dividends of a resident
individual». Household `dividends` are read as ordinary dividends of a resident company. Preference dividends and the
exceptions of s. 65 (4B)-(4D) are not distinguished. -/
def dividendWithholding (d : Int) : Int := divR .down (1500 * pos d) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dividendWithholding 100000 == 15000 ∧ dividendWithholding (-1) == 0

def dividendFamily26 : Family :=
  { name := "1100 Withholding tax on dividends (resident individual)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company || g.household.dividends ≤ 0 then [] else
      [charge .pit "Withholding tax on dividends (15 %)" g.household.dividends pos dividendWithholding (event := "household")
        (level := .central) (bearer := .withheld)
        (statute := "Income Tax Act Cap. 73 s. 65 (4A) as amended by Act 2020-10 s. 9 (a): 15 % withheld by a resident company from dividends paid to a resident individual; s. 48C: payment in full of the tax on that income")] }

def model : GlobalModel :=
  { BbGlobal.model.forYear plan with
    families := (BbGlobal.model.forYear plan).families ++ [dividendFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BbGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((BbGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Corporation tax"].all fun n => (BbGlobal.model.families.filter (·.name == n)).length == 1
end BbGlobal.Y2026

namespace BbGlobal
open TaxKernel TaxKernel.Global

/-- Barbados with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BbGlobal
