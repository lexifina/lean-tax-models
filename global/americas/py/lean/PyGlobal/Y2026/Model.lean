import PyGlobal.Model
import TaxKernel.Global2

/-!
# Paraguay: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


(original configuration no longer present).
Owner citation/coverage updates:,
input; all other generated content preserved.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (CIAT) | same |
| CIT | unchanged (CIAT) | same |
| PIT | same fixed IRP core; primary entry/band provisions reviewed; stated coverage gaps retained | same |
| others | unknown | |
-/

namespace PyGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PyGlobal.model.families.filter fun f => ["Impuesto al Valor Agregado", "1200 Impuesto a la Renta Empresarial (IRE)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["IRP: rentas y ganancias del capital (8 %)", "IPS aporte patronal"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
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
  | "Impuesto al Valor Agregado" => .replace ((PyGlobal.model.families.filter (·.name == "Impuesto al Valor Agregado")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["IRP: rentas y ganancias del capital (8 %)", "IPS aporte patronal"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Impuesto al Valor Agregado: rate unchanged for 2026 (CIAT tax-rate database, no 2025-26 measure on the rate: secondary)" } })
  | "1200 Impuesto a la Renta Empresarial (IRE)" => .replace ((PyGlobal.model.families.filter (·.name == "1200 Impuesto a la Renta Empresarial (IRE)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["IRP: rentas y ganancias del capital (8 %)", "IPS aporte patronal"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley6380/2019 arts43,75,76; fixed provisions reviewed in the official DNIT text, Decreto3181/2019 and Decreto6515/2021, and current INR library on2026-11-26. IDU and INR follow the category-specific rule cited above; no annual indexed amount." else "; 2026: 1200 Impuesto a la Renta Empresarial (IRE): rate unchanged for 2026 (CIAT tax-rate database, no 2025-26 measure on the rate: secondary)") } })
  | "5121 Impuesto Selectivo al Consumo" =>
    .replace [{ PyGlobal.Consumption.iscF with run := fun a g p =>
      ((PyGlobal.Consumption.iscF.run a g p).map (fun ch =>
        if ch.tax == PyGlobal.Consumption.dieselName || ch.tax == PyGlobal.Consumption.marineDieselName || ch.tax == PyGlobal.Consumption.zeroBeerName then ch else
          ch.citeYear 2026 "Decreto 3109/2019 Anexo arts. 8-9 (Decreto 8878/2023): the DNIT decree list read 2026-11-22 (decrees of 2025 and 2026) holds no change to the tobacco and drink rates (research entry 3)")) }]
  | "2200 IPS employer contribution" =>
    .same "Ordinary employer total16.5% in2025/2026: Ley98/1992 art2/replacedDL1860art17(b),14%; Ley7446/2024 arts7,9,12/new17(bis),additional2.5%. OfficialGazette269,30December2024, effective31December2024; primary provisions read. No minimum wage amount or budget-allocation rate is substituted for the total contribution."
  | "4100 impuesto inmobiliario (Ley 125/91, Ley 6380/19)" => .same "PwC WWTS Paraguay (reviewed 19.10.2026, developments: e-invoicing only): impuesto inmobiliario 1 % / 0,5 % unchanged (kernel maintainer K2b)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([PyGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Deloitte Paraguay Highlights 2026 (updated January 2026): IRP 8 % to PYG 50 m, 9 % to 150 m, 10 % above; dividends to residents 8 % (IDU), occasional capital gains of individuals 8 %; the PIT is unchanged for 2026 (R-earlier). Capital-income rules of Ley 6380/2019 as modelled. Built by withStack: replace with the 2026 PIT, never .same. (withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)" => .replace ((PyGlobal.model.families.filter (·.name == "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ (if ch.statute.startsWith "Decreto7047/2022" then "; 2026: Decreto7047/2022 art1/Annex31 and Ley6380 arts51,56(3),60,64; fixed prior-deduction rule read in official sources on2026-11-26" else "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input") } })
  | "2200 Employer contributions on additional domestic wages" => .same "Ley98/1992 art2/replacedDL1860art17(b),14%; Ley7446/2024 arts7,9,12/newart17(bis), additional2.5%; total16.5% in2025/2026. OfficialGazette269,30December2024, effective31December2024. Budget transition does not reduce total employer levy."
  | "2100 IPS additional domestic wages" => .same "Ley98/1992 art2 replacing Decreto-Ley1860/1950 art17(a), worker9%; Ley4169/2010 art1. Ordinary insured-employment convention, fixed2025/2026 provisions, held official acts read2026-11-26. Employer contribution is computed separately from employee contributions."
  | "1100 IRP domestic additional personal services" => .same "Ley6380/2019 arts48,49,51,53,62,63,64,69: fixed domestic dependent and independent personal-service income rule, worker-contribution exclusion and individual attribution; current official act read2026-11-26 for2025/2026. Existing income kind/person/source, no new confirmation input."
  | "1100 IRP domestic royalties" => .same "Ley6380/2019 arts48,49,53,57(4),59(3),60,61; Decreto3184/2019 Annex19,46. Fixed8% domestic royalty rule, reviewed against official DNIT law and current IRP library on2026-11-26; foreign and mixed-use rights require separate source facts."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Ley6380/2019 arts62,63,69,139: fixed IRP entry amount and progressive bands, reviewed in current official DNIT law for2025/2026; no automatic minimum-wage indexation. Mandatory worker contributions are excluded before the entry test. Official CNV IRP-RSP Deducibilidad de aportes voluntarios, January-June2021, explicitly interprets this threshold; source SHA25606421980f421fe60ade9d540fe4c137dc76e682a45304cd6016499e78663d0b8. Shared PyTax.person applies bothyears; first-year timing, special contributions and other stated coverage gaps remain.",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte Paraguay Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" As in the 2025 model." }, { oecd := .salesTax, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check" }, { oecd := .wealth, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check" }] ++ [{ oecd := .transactions, why := "4400: no stamp tax and no real-estate transfer tax in 2026: PwC WWTS Paraguay (reviewed 19.10.2026; developments: e-invoicing only): 'There are no stamp taxes in Paraguay'" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, PRY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The special paving contribution yields no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["Paraguay 2026: kernel 2.10.0 dated model; family statuses in PyGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => PyGlobal.Personal.unsupported args g ++ PyGlobal.RealProperty.notes g ++ PyGlobal.Corporate.serviceNotes g ++ PyGlobal.Corporate.creditNotes g ++ PyGlobal.Capital.territorialNotes g ++ PyGlobal.Capital.royaltyNotes g ++ droppedNotes args g ++ PyGlobal.Social.unsupported args g ++ PyGlobal.Consumption.energyNotes g ++ PyGlobal.Consumption.dieselNotes g ++ PyGlobal.Consumption.beverageNotes g ++ PyGlobal.Consumption.zeroBeerNotes g ++ PyGlobal.Consumption.iscImportNotes g }

/-- Decreto-Ley N° 1860/50 art. 17 inc. i) as replaced by Ley N° 98/1992 art. 2 (official BACN text; reprinted unchanged by
Ley N° 3990/2010 and not amended by Ley N° 7446/2024): among the resources of the Instituto de Previsión Social, "La
cuota del beneficiario de Jubilaciones y Pensiones, que será del 6% (seis por ciento) del monto de los respectivos
beneficios". An adult's `pension` is taken as a retirement or survivor's pension of the Instituto; a pension of
another fund is stated with `pyPensionNotIps` true on the adult. -/
def ipsPensionerFamily26 : Family :=
  { name := "2100 IPS: cuota del beneficiario de jubilaciones y pensiones (6 %)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filterMap fun (a, i) =>
        let raw := (arrField g.household.raw "adults").toList.getD i Lean.Json.null
        if a.pension ≤ 0 || raw.getObjValD "pyPensionNotIps" == Lean.Json.bool true then none else
        some (charge .sscEmployee "IPS: cuota del beneficiario de jubilaciones y pensiones (6 %)" a.pension id
          (fun b => divR .halfUp (6 * b) 100) (event := s!"adult {i + 1}") (level := .social)
          (statute := "Decreto-Ley N° 1860/50 art. 17 inc. i) (Ley N° 98/1992 art. 2): 6 % of the pension paid by the Instituto de Previsión Social"))) }

def model : GlobalModel :=
  { PyGlobal.model.forYear plan with
    families := (PyGlobal.model.forYear plan).families ++ [ipsPensionerFamily26] }

#guard (PyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
#guard ((PyGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [PyGlobal.Capital.capF.name]

end PyGlobal.Y2026

namespace PyGlobal
open TaxKernel TaxKernel.Global

/-- Paraguay with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end PyGlobal
