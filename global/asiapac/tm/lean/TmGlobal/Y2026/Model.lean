import TmGlobal.Model
import TaxKernel.Global2

/-!
# Turkmenistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


TM VAT unsupported propagation subsequently generated; imported-excise warning generated.

| 2025 family | 2026 |
|---|---|
| PIT | same: Tax Code arts. 192 (1), 172 (2) (tm pit) |
| CIT and withholding, VAT and excise | same (B as 2025): arts. 103, 119, 172 (1), 180 (3) unchanged (tm 0-3) |
-/

namespace TmGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Current domestic-production base read in the official consolidated Tax Code. -/
def domesticFamily26 : Family :=
  {
    name := "5111 НДС, 5121 акциз"
    covers := [.vat, .excise]
    run := fun a g p =>
      (TmGlobal.Consumption.families.flatMap fun f => f.run a { g with year := 2025 } p).map fun c =>
        if c.oecd == .excise then { c with statute := c.statute ++ "; Read officialMejlis TaxCode10 served26November2026 articles117(1),(9),(12),119: domestic value includes excise/excludes VAT, rates34.5/44.85/70.15/88.55/40%; reserve deduction assumed already net. Currentconsolidation last119amendment30November2024. Imported excise treatment uncomputed; later unconsolidated amendments unread." } else c
  }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Tax Code art. 172 (1) profit tax (last worded 3.6.2023) and art. 180 (3) non-residents 15 % (last amended 8.6.2019) in the Mejlis consolidated Tax Code served 20.11.2026 (amending laws to 30.9.2025); residual gap: a 2026 amendment not yet consolidated (A; 2025 kept)"
  | "5111 НДС, 5121 акциз" => .replace [domesticFamily26]
  | "6000 target fee for improvement of towns and villages (Tax Code arts. 207-208)" =>
    .same "Tax Code arts. 207-208 (last worded by the Law of 1.12.2018) in the Mejlis consolidated Tax Code served 20.11.2026 (amending laws to 30.9.2025): 5 manat a month for other individuals, unchanged (A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tax Code art. 192 (1) 10 % (worded by the Law of 3.6.2023) and art. 172 (2) dividends 15 % as in the 1.x model: the Mejlis consolidated Tax Code served 20.11.2026 incorporates amending laws to 30.9.2025 and cites no 2026 amending law (tm pit, A)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "It does levy, as a local fee, a target fee for the improvement of towns and villages on every employed resident individual of 5 manat a month (arts. 207-208, last amended 1.12.2018; individual ent ..." }, { oecd := .wealth, why := "not levied in both years: Mejlis consolidated Tax Code as served 20.11.2026 (amending laws to 30.9.2025 incorporated; the in-force text in late 2026) Part II holds only VAT, excise, subsoil tax, p ..." }, { oecd := .estate, why := "not levied in both years: Mejlis consolidated Tax Code as served 20.11.2026 (amending laws to 30.9.2025 incorporated; the in-force text in late 2026) Part II has no inheritance or gift tax, and PI ..." }],
    notes := ["Turkmenistan 2026: kernel 2.10.0 dated model; family statuses in TmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => TmGlobal.Other.unsupported args g ++ TmGlobal.Consumption.vatSpecialUnsupported g ++ TmGlobal.Consumption.importExciseUnsupported g }

def model : GlobalModel := TmGlobal.model.forYear plan

#guard (TmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TmGlobal.Y2026

namespace TmGlobal
open TaxKernel TaxKernel.Global

/-- Turkmenistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TmGlobal
