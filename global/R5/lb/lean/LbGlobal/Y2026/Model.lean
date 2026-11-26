import TaxKernel.Global2
import LbGlobal.Model
import LbGlobal.Y2026.Social

/-!
# LB: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|

-/

namespace LbGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LbGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["ضريبة الأرباح (المادة 32)", "رسم الانتقال", "الضريبة على القيمة المضافة"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 ضريبة الأرباح" =>
    .same "PwC Lebanon corporate significant developments (last reviewed 1.7.2026) lists no change to the corporate income tax rate for 2025-26: ضريبة الأرباح 17 % on capital companies as in 2025 (secondary). The family's non-resident and movable-capital withholding charges (DL 144/1959 arts. 41-42, 70-72 bis) belong to entry 1, the same decree-law and family, and carry its evidence (hand tie)"
  | "2200 NSSF employer contributions" =>
    .replace [LbGlobal.Y2026.social26]
  | "4100 Built property tax (net rental income) (Y1)" => .same "Bracket table read in the Ministry of Finance Citizen Budget 2024 (Article 51 of Budget Law 324 of 15.2.2024, built property tax on annual net income from built property, LBP): 4 % below 1.2 billion; 6 % from 1.2 to 2.4 billion; 8 % from 2.4 to 3.6 billion; 11 % from 3.6 to 6 billion (the document misprints \"3.6 million\"); 14 % above 6 billion. From the 2024 income an owner-occupied residential unit has a deduction of LBP 360 million from its annual net income. The tax is progressive by slice. PwC Lebanon (reviewed 1.7.2026) names no 2025 or 2026 change and the 2025 and 2026 Citizen Budget pamphlets show none, so the table holds for 2025 and 2026. The article text of the Budget Law itself was not read (the Constitutional Council annulled other articles on 9.4.2024; none of them is the built-property article as far as the Citizen Budget shows), hence B."
  | "5111 الضريبة على القيمة المضافة, 5121 رسم الاستهلاك الداخلي" =>
    .replace ((LbGlobal.model.families.filter (·.name == "5111 الضريبة على القيمة المضافة, 5121 رسم الاستهلاك الداخلي")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["رسم الفراغ (proportional transfer fee on sales)", "رسم الاستهلاك الداخلي"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: PwC Lebanon 1.7.2026: standard VAT rate 11 %; the 2026 Budget Law changed only input-VAT deductibility (leased cars over USD 30,000, utilities, telecoms, fuel), refunds (LBP 200 m minimum) and the filing deadline, not the rate or the exemptions modelled. (kept; the entry 8 charges of this family are listed incomplete)") } })
  | "4300 رسم الانتقال; 4400 رسم الفراغ" =>
    .replace ((LbGlobal.model.families.filter (·.name == "4300 رسم الانتقال; 4400 رسم الفراغ")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["رسم الفراغ (proportional transfer fee on sales)", "رسم الاستهلاك الداخلي"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: the 2026 Budget Law (Law 40 of 10.2.2026) art. 45 re-enacts the inheritance duty regime; the Finance Minister decision gives the exempt part of each net share for deaths from 16.11.2022 as LBP 2.4 billion for each descendant, spouse and parent, 960 million for siblings and other ascendants, 480 million for other heirs: the same amounts as 2025 (Decree 56/2025 art. 23), so for a death in 2025 or 2026 they are unchanged; the slice table is the 2025 model's (rates 3-45 %); PwC 1.7.2026 reports higher thresholds for the older death-date classes, whose amounts were not found (secondary source) (kept; the entry 6 charges of this family are listed incomplete)") } })
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 income tax and employee contributions are applied on the 2026 key; no 2026 source was read",
    families := familyYear,
    absent := [],
    notes := ["LB 2026: kernel 2.10.0 dated model; family statuses in LbGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => LbGlobal.Y1Property4.notes26 g ++ [] ++ droppedNotes args g ++ (LbGlobal.Y2026.notes26 g) ++ (((((LbGlobal.model.families.filter (·.name == "5111 الضريبة على القيمة المضافة, 5121 رسم الاستهلاك الداخلي")).flatMap fun f => f.run args g []).filter fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (incomplete)") ++ ((((LbGlobal.model.families.filter (·.name == "4300 رسم الانتقال; 4400 رسم الفراغ")).flatMap fun f => f.run args g []).filter fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (incomplete)")) }

def model : GlobalModel := LbGlobal.model.forYear plan

#guard (LbGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LbGlobal.Y2026

namespace LbGlobal
open TaxKernel TaxKernel.Global

/-- LB with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LbGlobal
