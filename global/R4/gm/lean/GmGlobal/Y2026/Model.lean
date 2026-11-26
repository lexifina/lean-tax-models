import GmGlobal.Model

/-!
# GM: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C270) read --year 2026 (cache customs/ |
-/

namespace GmGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GmGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Stamp duty on assignments and conveyances on sale (2 % of the amount, charged on the transferee)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((GmGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Stamp duty on assignments and conveyances on sale (2 % of the amount, charged on the transferee)", "Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["Withholding tax on payments to non-residents", "Corporation income tax", "SSHFC National Provident Fund, employer contribution (10 %)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C270) read --year 2026 (cache customs/cache/idb/C270_2026, 73 requests) for the 22 HS6 of customs/packs/gm.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C270): 50 ...") } })
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 income tax and employee contributions are applied on the 2026 key; no 2026 source was read",
    families := familyYear,
    absent := [],
    notes := ["GM 2026: kernel 2.10.0 dated model; family statuses in GmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := GmGlobal.model.forYear plan

#guard (GmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GmGlobal.Y2026

namespace GmGlobal
open TaxKernel TaxKernel.Global

/-- GM with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GmGlobal
