import TjGlobal.Model
import TaxKernel.Global2

/-!
# Tajikistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| every 2025 family and the PIT | unknown: not researched for 2026 |
| 3000, 4200, 4300 | not levied (citations, A) |
-/

namespace TjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((TjGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on dividends (12 %, final)", "Withholding tax on interest (12 %, final)", "Tax on real estate (residential)", "Андози арзиши иловашуда (НДС)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

def corporate26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let bp := if g.company.flags.contains "financial" || g.company.flags.contains "mobile" then 2000 else 1800
      let regime : CorpRegime := { TjGlobal.Corporate.cit g.company with sched := Schedule.flat bp }
      [regime.citCharge g.company "TaxCode183(4),397(13), officialTaxCommittee edition17June2026 read: production13% expires31Dec2025,18% from1Jan2026; financial/mobile20%, other18%; loss mechanics retain2025 model, full2026 coverage unverified"]
      ++ TjGlobal.Corporate.wht.charges g.company }

#guard ((corporate26.run [] { id := "production-check", entity := .company, household := { id := "production-check" }, company := { profit := 1000000, flags := ["production"] } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "finance-check", entity := .company, household := { id := "finance-check" }, company := { profit := 1000000, flags := ["financial"] } } []).map (·.due)) == [200000]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .replace [corporate26]
  | "1100 capital income (final/schedular)" => .same "TaxCode237(1)-(2),238(1)-(3), officialTaxCommittee edition17June2026 read: individual dividends/interest12% final; domestic ordinary recipients as in2025 model"
  | "2200 employer social contributions" => .same "TaxCode328,330,332(1), officialTaxCommittee edition17June2026 read: private employer20%; budget25% remains outside2025 household allocation"
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "TaxCode183,191,332 officialedition17June2026 read: residentmain-job12%, other15%, employeeprivate2%/public1%, personaldeductiontwoindicatorsmonthly. Indicator75TJS and fullPIT rule: carried forward, 2026 unverified; budget2026 index not read",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" },
               { oecd := .wealth, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" },
               { oecd := .estate, why := "Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code editions 14.05.2025 (copy of 2025-06-13), 17.12.2025 and 17.06.2026 (fetched 2026-11-22, tj_tc_20260617_tj.pdf; edition list tj_taxcode_live_20261122....; A, 2026)" }],
    notes := ["Tajikistan 2026: kernel 2.10.0 dated model; family statuses in TjGlobal/Y2026/Model.lean", "TJ 4400: securities transaction tax not levied in 2026 (Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24, closed list of taxes); the 4400 state duty on notarised transfers of property is levied and not modelled"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

def model : GlobalModel := TjGlobal.model.forYear plan

#guard (TjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TjGlobal.Y2026

namespace TjGlobal
open TaxKernel TaxKernel.Global

/-- Tajikistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TjGlobal
