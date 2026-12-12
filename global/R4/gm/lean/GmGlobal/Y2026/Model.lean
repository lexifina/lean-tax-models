import GmGlobal.Model

/-!
# GM: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gm.json` (GRA Stamp Act source update by owngm, 2026-11-26). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gm_cfg_owngm_2026-11-26.json`.

| 2025 family | 2026 |
|---|---|
| 2025 family | 2026 |
|---|---|
| 4400 Stamp duty on assignments and conveyances | same rate (B): 2019 Order 2% row; base and exemptions remain open (grade C overall) |
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026; existing evidence retained |
-/

namespace GmGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GmGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Stamp duty on assignments and conveyances on sale (2 % of the amount, charged on the transferee)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "1200 Corporation income tax" =>
    .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "2200 SSHFC National Provident Fund, employer contribution (10 %)" =>
    .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "4400 Stamp duty on assignments and conveyances on sale (2 % of the amount, charged on the transferee)" =>
    .same "2019 Order Schedule p. 20: “Assignment/Conveyance | 2% of amount | The assignment or transferee”; original Cap. 82:01 Schedule item 14: “The transferee”. Official GRA downloads page snapshot fetched 2026-11-26 (SHA256 03ce48dd2376915651195d589be9e13a8808df455ad1ba8f1874832d86f0c3b3) lists the official PDF at https://www.gra.gm/download-file/5da4b7e9-ec4d-11ee-9a34-029254d29bb1; held at global/R4/gm/law/Gambia_Stamp_Act_Cap_82-01_Issue_1-2009_with_2019_Amendment.pdf (SHA256 d9ac10df9d8a9125c42881b24d6d8729762e16af0a7af4f439a6728f809d9ae3). The PDF is Stamp Act Cap. 82:01 [Issue 1/2009] with Legal Notice No. 18 of 2019, Stamp Act (Amendment of Schedule) Order 2019, Schedule, published in The Gambia Gazette No. 34, 4 October 2019. Order clause 2 amends rates and duties under s. 3. The schedule rows are visually verified on PDF p. 20. For the current 2025 and 2026 model years, the official GRA download index still lists this same version; no later stamp-specific amendment was located in the held official material. Continuation grade B. 2026 applies the same 2% rate listed by GRA. The 2026 family remains grade C: the model base max(price, assessed), instrument conditions, and s. 3 / Schedule exemptions remain unverified; no computation was changed. See global/owners/GM/FIXES.md."
  | "5123 customs import duties" => .replace (
  (GmGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
    { f with run := fun a g p =>
        ((f.run a g p).filter fun ch =>
          !(["Stamp duty on assignments and conveyances on sale (2 % of the amount, charged on the transferee)", "Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch =>
          { ch with statute := ch.statute ++
              (if (["Withholding tax on payments to non-residents", "Corporation income tax", "SSHFC National Provident Fund, employer contribution (10 %)"].any fun t => ch.tax.startsWith t)
               then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C270): the 50 model lines match the 2025 notification; source and method are recorded in y2026/research/gm.json (Reviewer R6; builder B7, B)") } }
)
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 PIT stub is applied on the 2026 key; no PIT amount is computed and no 2026 PIT statute was read",
    families := familyYear,
    absent := [],
    notes := ["GM 2026: kernel 2.10.0 dated model; family statuses in GmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := GmGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GmGlobal.Y2026

namespace GmGlobal
open TaxKernel TaxKernel.Global

/-- GM with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GmGlobal
