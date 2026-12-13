import TaxKernel.Global2
import XkGlobal.Model
import XkGlobal.Y2026.Req40GoldVat
import XkGlobal.Y2026.Req54AdminPenalty
import XkGlobal.Y2026.Req86SmallCit
import XkGlobal.FamilyIds

/-!
# XK: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/xk.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/xk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Tatimi mbi vlerën e shtuar | same (B): PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 1200 Tatimi në të ardhurat e korporatave | same (B): PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 1200 Withholding tax (dividends, services) (pass 8) | same (B): PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
| 2200 employer contributions (gap pass) | same (B): PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for  |
-/

namespace XkGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Tatimi mbi vlerën e shtuar" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). VAT 18 %, 8 % list and EUR 30 000 registration threshold as in 2025 (PwC corporate other taxes 7.8.2026); 05/L-037 not amended 2025-26. (Reviewer R15; builder B12, B)"
  | "1200 Tatimi në të ardhurat e korporatave" =>
    .replace [XkGlobal.Y2026.Req86SmallCit.ordinaryCitFamily26]
  | "1200 Withholding tax (dividends, services) (pass 8)" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). (Reviewer R15; builder B12, B)"
  | "2200 employer contributions (gap pass)" =>
    .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). Employer pension contribution 5 % (04/L-101 not amended 2025-26; (Reviewer R15; builder B12, B)"
  | "5200 Taksa rrugore dhe ekologjike e automjeteve (reviewer F2)" => .same "unchanged in 2026: no law of 2025-26 amends 04/L-117 (kosovo-law laws.csv screened to 10.11.2026; PwC Kosovo 7.8.2026) (reviewer R15, A) (reviewer F2)"
  | "1100 Gains of individuals on shares and property (disposals) (reviewer F3)" => .replace [XkGlobal.F3Stack0.family26 (base)]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). PIT 0 % to EUR 3 000, 8 % to 5 400, 10 % above (PwC 7.8.2026) = the 1.x schedule (05/L-028 neni 6 as replaced by 08/L-142); employee pension 5 % unchanged. (research B; builder B12)",
    families := familyYear,
    extra := [XkGlobal.Y2026.Req40GoldVat.family, XkGlobal.Y2026.Req54AdminPenalty.family, XkGlobal.Y2026.Req86SmallCit.family],
    absent := [{ oecd := .wealth, why := "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). \"There are no net wealth/worth taxes in Kosovo\" (PwC individua ... (builder B12)" },
               { oecd := .estate, why := "PwC Kosovo pages last reviewed 7.8.2026 (\"no significant corporate tax developments ... during the past year\"; none for individuals). (builder B12)" }] ++ [{ oecd := .transactions, why := "4400: no real-estate transfer tax and no stamp tax in 2026: kosovo-law screen of every law to 10.11.2026 (none touches 06/L-005) and PwC Kosovo 7.8.2026 (reviewer R15, B) (reviewer G1)" }],
    notes := ["XK 2026: kernel 2.10.0 dated model; family statuses in XkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => XkGlobal.F3Stack0.notes26 (base) args g ++ XkGlobal.F2Vehicles6.notes26 g ++ XkGlobal.Y2026.Req40GoldVat.notes g ++ XkGlobal.Y2026.Req54AdminPenalty.notes g ++ XkGlobal.Y2026.Req86SmallCit.notes g }

/-- L057 (reviewer D10): the 2026 model also names gold transaction kinds outside `GoldTxKind` (`goldKindNotes`). -/
def model : GlobalModel := { XkGlobal.model.forYear plan with
  inputNotes := fun g => (XkGlobal.model.forYear plan).inputNotes g ++ XkGlobal.Y2026.Req40GoldVat.goldKindNotes g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (XkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard XkGlobal.model.families.all fun f => (f.name == "1200 Tatimi në të ardhurat e korporatave") == (f.id == some XkGlobal.FamilyIds.fam1200TatimiNeTeArdhuratEKorporatave)
#guard model.families.all fun f => (f.name == "1200 Tatimi në të ardhurat e korporatave") == (f.id == some XkGlobal.FamilyIds.fam1200TatimiNeTeArdhuratEKorporatave)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard XkGlobal.model.families.all fun f => (f.name == "5200 Taksa rrugore dhe ekologjike e automjeteve (reviewer F2)") == (f.id == some XkGlobal.FamilyIds.fam5200TaksaRrugoreDheEkologjikeEAutomje)
#guard model.families.all fun f => (f.name == "5200 Taksa rrugore dhe ekologjike e automjeteve (reviewer F2)") == (f.id == some XkGlobal.FamilyIds.fam5200TaksaRrugoreDheEkologjikeEAutomje)
-- provenance: property (L057 reviewer D13: on the base and year models, picking the kernel stacking family by its typed id selects exactly the families its printed name did)
#guard XkGlobal.model.families.all fun f => (f.name == XkGlobal.F3Stack0.name) == (f.id == some TaxKernel.Global.stackFamilyId)
#guard model.families.all fun f => (f.name == XkGlobal.F3Stack0.name) == (f.id == some TaxKernel.Global.stackFamilyId)
end XkGlobal.Y2026

namespace XkGlobal
open TaxKernel TaxKernel.Global

/-- XK with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end XkGlobal
