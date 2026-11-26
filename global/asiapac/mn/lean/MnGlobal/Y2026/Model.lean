import MnGlobal.Model

/-!
# Mongolia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (legalinfo.mn consolidations with amendment notes to 2026).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (insurance ceilings not re-read) |
| VAT + excise, property tax, stamp duty | unchanged |
| 1200 | CIT kept, withholding C |
| capital income, property sales, employer, customs | unknown |
-/

namespace MnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MnGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 transfer duties on property" =>
    .same "State stamp duty law art. 9.1.2 untouched (the 2026-07-03 law changes art. 15.3 only)"
  | "4100 үл хөдлөх эд хөрөнгийн албан татвар" =>
    .same "Immovable property tax law (law 39) current text (legalinfo.mn, 2026-11-21): no 2025-26 amendment note"
  | "4100 Үл хөдлөх эд хөрөнгийн албан татвар (Khural rate)" =>
    .same "Immovable property tax law (law 39) current text (legalinfo.mn, 2026-11-21): no 2025-26 amendment note"
  | "5111 Value added tax; 5121 excise tax" =>
    .same "VAT law: the 2026-06-26 amendments apply from 2027-01-01, nothing in force in 2026 changes art. 11-12 (10 %); excise law art. 6.1.1 column 2025-2026 untouched (sugary drinks clause from 2027)"
  | "1100 capital income (final/schedular)" =>
    .same "PIT law art. 21.2.4 (10 % on rent, royalties, dividends, interest) last amended 10.11.2023; arts. 15.1, 16, 17.1.2-17.1.3 no 2025-26 note; the 26.6.2026 and 3.7.2026 acts apply from 1.1.2027 (mongolia-law current texts (legalinfo.mn, 2026-10-28) with per-provision amendment notes)"
  | "1100 PIT on immovable property sales" =>
    .same "PIT law art. 21.2.1 (2 % of the sale price of immovable property) and art. 17 carry no amendment note; the 2026 acts apply from 1.1.2027 (mongolia-law current texts (legalinfo.mn, 2026-10-28) with per-provision amendment notes)"
  | "1200 corporate income tax and withholding" =>
    .same "CIT law art. 20 rates untouched in 2026: 20.1 rewritten by the law of 26.6.2026 from 1.1.2027 only; 20.2.4 (20 % on non-residents' income, the rate applied) last amended 10.11.2023; 20.2.6 (5 % on interest on Mongolian banks' borrowings, amended 3.7.2026) not applied (mongolia-law current texts (legalinfo.mn, 2026-10-28) with per-provision amendment notes)"
  | "2200 employer social contributions" =>
    .same "Social insurance law (SIGL) art. 18.1 employer rates 10.5 / 11.5 / 12.5 % to 31.12.2026 (the law of 2.7.2026 sets 10.4-12.3 % and a ceiling from 1.1.2027 only); employer health insurance 2 % (Government resolution No. 02 of 2.1.2025) not re-read for 2026 (mongolia-law current texts (legalinfo.mn, 2026-10-28) with per-provision amendment notes)"
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((MnGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PIT law art. 21.1 keeps the 2022 wording (10 / 15 / 20 %) for 2026 (the 2026-06-26 rewrite applies from 2027); social and health insurance ceilings (minimum-wage based, Government resolution of 2025) not re-read for 2026",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2, current text in mongolia-law (commit ee3e995c2c78, 2026-10-28, legalinfo consolidation) lists all 29 Mongolian taxes and charges: no payroll tax among them (social insurance is outside" },
               { oecd := .wealth, why := "Not levied in 2026: not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2, current text in mongolia-law (commit ee3e995c2c78, 2026-10-28, legalinfo consolidation) lists all 29 Mongolian taxes and charges: no net wealth tax among them (7.2.14 is the immovable " },
               { oecd := .estate, why := "Not levied in 2026: not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2, current text in mongolia-law (commit ee3e995c2c78, 2026-10-28, legalinfo consolidation) lists all 29 Mongolian taxes and charges: 7.2.22 names an inheritance and gift tax, but no law l" }],
    notes := ["Mongolia 2026: kernel 2.10.0 dated model; family statuses in MnGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

def model : GlobalModel := MnGlobal.model.forYear plan

#guard (MnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MnGlobal.Y2026

namespace MnGlobal
open TaxKernel TaxKernel.Global

/-- Mongolia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MnGlobal
