import TaxKernel.Global2
import ScGlobal.Model

/-!
# SC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sc.json` (rows of build/bB13/gap_snapshot.json) by builder B13. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sc_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Value added tax | same (B): VAT Third Schedule 15 % untouched (SI 20/2025 adds a temporary FIFA ticket exemption, SI 56/2025 renames an authority).  |
| 5121 Excise tax | same (B): complete screen of the SRC legislation page (fetched 23.11.2026; lists every tax Act and S.I. by tax, current to Act 13  |
-/

namespace ScGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ScGlobal.model.families.filter fun f => ["5111 Value added tax", "5121 Excise tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Business tax on payments to non-residents (s. 8)", "Business tax (entities)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value added tax" => .replace ((ScGlobal.model.families.filter (·.name == "5111 Value added tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Business tax on payments to non-residents (s. 8)", "Business tax (entities)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: VAT Third Schedule 15 % untouched (SI 20/2025 adds a temporary FIFA ticket exemption, SI 56/2025 renames an authority). (Reviewer R13; builder B13, B)" } })
  | "5121 Excise tax" => .replace ((ScGlobal.model.families.filter (·.name == "5121 Excise tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Business tax on payments to non-residents (s. 8)", "Business tax (entities)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: complete screen of the SRC legislation page (fetched 23.11.2026; lists every tax Act and S.I. by tax, current to Act 13 of 2026 and S.I. 68 of 2026): the 2025-26 instruments are SI 9, 102 of 2025 (CRS), SI 20 and 56 of 2025 (VAT First/Second Schedule exemptions, read), SI 55 of 2025 (excise remi ... (Reviewer R13; builder B13, B)" } })
  | "1200 Business tax (entities)" =>
    .same "Business Tax: the latest instruments are SI 102, 107, 108 of 2024 (in the 2025 model); entities 15 % on the first SCR 1,000,000 and 25 % above unchanged.; Business Tax First Schedule item 3 (non-resident withholding) last amended by SI 107/2024 (in the 2025 model): ordinary technical fees 15 %, qualifying management fees payable by a financial institution operating in Seychelles 33 % under S.I. 92/2010; subject to Business Tax Act ss. 5, 8 and 66. Item 3(e) nonresident deposit and bank-to-bank rates in S.I. 107/2024 retained for 2026. (Reviewer R13; builder B13, B)"
  | "6000 Tourism Marketing Tax (reviewer F3)" => .replace [ScGlobal.F3Company1.family26]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 income tax and employee contributions are applied on the 2026 key; no 2026 source was read",
    families := familyYear,
    absent := [],
    notes := ["SC 2026: kernel 2.10.0 dated model; family statuses in ScGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.entity == .company then ScGlobal.scServiceNotes g else []) ++ ScGlobal.F3Company1.notes26 g ++ [] ++ droppedNotes args g }

def model : GlobalModel := ScGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ScGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ScGlobal.Y2026

namespace ScGlobal
open TaxKernel TaxKernel.Global

/-- SC with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ScGlobal
