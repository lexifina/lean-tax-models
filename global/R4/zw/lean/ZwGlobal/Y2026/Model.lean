import ZwGlobal.Model
import ZwGlobal.Y2026.Consumption

/-!
# Zimbabwe: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

7 of 2025; ZIMRA public notices of 2026, archived copy).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged: Finance Act 2025 leaves Part I | |
| 5111 VAT | changed: 15 % -> 15,5 % from 1.1.2026 (Finance Act 2025 s. 34) | `Y2026.Consumption` |
| 1200 CIT | unchanged | |
| stamp duty, ZINARA, dividends | unknown | |
-/

namespace ZwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ZwGlobal.model.families.filter fun f => ["1200 Corporate income tax", "4400 Stamp duty on the registration of acquisitions of immovable property (Item 6 (1) marginal bands)", "1100 Resident shareholders' tax on dividends (15 %; 10 % on listed securities)", "5111 Value Added Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .replace ((ZwGlobal.Y2026.consumptionFamilies26).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t) })
  | "1200 Corporate income tax" => .replace ((ZwGlobal.model.families.filter (·.name == "1200 Corporate income tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Income Tax Act [Chapter 23:06] / Finance Act [Chapter 23:04] Schedule to Chapter I Part II company rate 25 % not amended by Finance Act 2025 (No. 7 of 2025; s. 5-6 add only IFC expatriate / BKPO 15 % items, s. 4 a sports-expenditure credit s. 13C from 1.1.2026, not modelled) (Finance Act 2025 (No. 7 of 2025), Veritas copy held from the 2025 build; ZIMRA PN 05, 07, 08 of 2026, archived copy: A)" } })
  | "4400 Stamp duty on the registration of acquisitions of immovable property (Item 6 (1) marginal bands)" => .replace ((ZwGlobal.model.families.filter (·.name == "4400 Stamp duty on the registration of acquisitions of immovable property (Item 6 (1) marginal bands)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Finance Act 2025 (No. 7 of 2025) does not amend Finance Act ss. 15, 17, 19 or Chapter II, and its Income Tax Act schedule amendments touch only definitions; a 2026 Finance Act not screened" } })
  | "1100 Resident shareholders' tax on dividends (15 %; 10 % on listed securities)" => .replace ((ZwGlobal.model.families.filter (·.name == "1100 Resident shareholders' tax on dividends (15 %; 10 % on listed securities)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Finance Act 2025 (No. 7 of 2025) does not amend Finance Act ss. 15, 17, 19 or Chapter II, and its Income Tax Act schedule amendments touch only definitions; a 2026 Finance Act not screened" } })
  | "5200 Vehicle licence fees (ZINARA; annual, by vehicle mass, in US$)" =>
    .same "ZINARA licensing page (IA 21.10.2026) still applies SI 67 of 2024 with the same US$ index by mass"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Finance Act [Chapter 23:04] Schedule to Chapter I Part I (individual bands and credits) not amended by Finance Act 2025 (No. 7 of 2025; s. 5-6 add only the IFC expatriate 15 % item); ZIMRA tax-tables page lists no 2026 table (live 22.11.2026) (Finance Act 2025 (No. 7 of 2025), Veritas copy held from the 2025 build; ZIMRA PN 05, 07, 08 of 2026, archived copy: A); year of assessment = calendar 2026",
    families := familyYear,
    absent := [],
    notes := ["Zimbabwe 2026: kernel 2.10.0 dated model; family statuses in ZwGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ZwGlobal.Y2026.consumptionNotes26 g ++ ZwGlobal.corporateNotes g ++ ZwGlobal.otherNotes g ++ droppedNotes args g }

def model : GlobalModel := ZwGlobal.model.forYear plan

#guard (ZwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ZwGlobal.Y2026

namespace ZwGlobal
open TaxKernel TaxKernel.Global

/-- Zimbabwe with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end ZwGlobal
