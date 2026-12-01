import GwGlobal.Model
import GwGlobal.Y2026.Oge2026
import GwGlobal.Y2026.Ci2026

/-!
# GW: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read --year 2026 (cache customs/ |
-/

namespace GwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GwGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((GwGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read --year 2026 (cache customs/cache/idb/C624_2026, 73 requests) for the 22 HS6 of customs/packs/gw.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C624): 50 ..." } })
  | "5111 Imposto sobre o Valor Acrescentado (IVA)" =>
    .same "carried forward, 2026 unverified: current official MEF OGE2026 PDF downloaded26Nov2026 still leaves law number/date blank; no enacted amendment identified. 2025 computation retained pending enacted text; source Y26/work/y26b/sources/GW_fresh165.txt."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified: current official MEF OGE2026 PDF downloaded26Nov2026 still leaves law number/date blank; no enacted amendment identified. 2025 computation retained pending enacted text; source Y26/work/y26b/sources/GW_fresh165.txt.",
    families := familyYear,
    extra := [GwGlobal.Y2026.Ci.family],  -- rc 1 Dec 2026: contribuição industrial 25 %, 1 % minimum, derrama 2 % (Y2026/Ci2026.lean)
    absent := [],
    notes := ["GW 2026: kernel 2.10.0 dated model; family statuses in GwGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ["1100 IDPC 2026: not computed; new tax appears in official budget copy with blank law number/date, enacted provision not read. The predecessor2025 Imposto de Democracia was unpriced, so no amount can be carried. Other budget-amendment classifications/exemptions remain unverified."] ++ [] ++ droppedNotes args g ++ ((if g.consumption.any (fun s => s.good == .food || s.good == .transport) then ["5111 IVA: 2025 classification carried forward, 2026 unverified; current MEF budget PDF law number/date blank, enactment not read."] else [])) }

def model : GlobalModel := GwGlobal.model.forYear plan

#guard (GwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GwGlobal.Y2026

namespace GwGlobal
open TaxKernel TaxKernel.Global

/-- GW with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GwGlobal
