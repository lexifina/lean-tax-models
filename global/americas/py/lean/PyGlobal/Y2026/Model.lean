import PyGlobal.Model
import TaxKernel.Global2

/-!
# Paraguay: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| VAT | unchanged (CIAT) | same |
| CIT | unchanged (CIAT) | same |
| PIT | unknown | |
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
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["IRP: rentas y ganancias del capital (8 %)", "IPS aporte patronal"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: PwC WWTS Paraguay (all pages last reviewed 19.10.2026; significant developments: e-invoicing only; individuals none). Non-resident tax (INR, Ley 6380/19 art. 76): withholding at 15 % on the presumed base fixed by type of service, definitive, as modelled (15 %; presumed bases not applied, as in 2025). (charges no longer dropped)" else "; 2026: 1200 Impuesto a la Renta Empresarial (IRE): rate unchanged for 2026 (CIAT tax-rate database, no 2025-26 measure on the rate: secondary)") } })
  | "5121 Impuesto Selectivo al Consumo" =>
    .same "Decreto 3109/2019 Anexo arts. 8-9 (Decreto 8878/2023): the DNIT decree list read 2026-11-22 (decrees of 2025 and 2026) holds no change to the tobacco and drink rates (research entry 3)"
  | "2200 IPS employer contribution" =>
    .same "IPS Tabla N° 1 under Res. MTESS 670/2026 (2026 minimum-wage update, 7.8.2026): empleador 16,5 % as in 2025; Ley 98/1992 not read, the table restates it (B)"
  | "4100 impuesto inmobiliario (Ley 125/91, Ley 6380/19)" => .same "PwC WWTS Paraguay (reviewed 19.10.2026, developments: e-invoicing only): impuesto inmobiliario 1 % / 0,5 % unchanged (kernel maintainer K2b)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([PyGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Deloitte Paraguay Highlights 2026 (updated January 2026): IRP 8 % to PYG 50 m, 9 % to 150 m, 10 % above; dividends to residents 8 % (IDU), occasional capital gains of individuals 8 %; the PIT is unchanged for 2026 (R-earlier). Capital-income rules of Ley 6380/2019 as modelled. Built by withStack: replace with the 2026 PIT, never .same. (withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)" => .replace ((PyGlobal.model.families.filter (·.name == "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "no 2025 IRP measure in CIAT; the minimum wage (Decreto, July of each year) moves the IRP bands and IPS base; the July-2026 minimum wage was not read. Unlock: DNIT/MTESS 2026 minimum-wage decree.",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte Paraguay Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" As in the 2025 model." }, { oecd := .salesTax, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check" }, { oecd := .wealth, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check" }] ++ [{ oecd := .transactions, why := "4400: no stamp tax and no real-estate transfer tax in 2026: PwC WWTS Paraguay (reviewed 19.10.2026; developments: e-invoicing only): 'There are no stamp taxes in Paraguay'" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, PRY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The special paving contribution yields no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["Paraguay 2026: kernel 2.10.0 dated model; family statuses in PyGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => PyGlobal.RealProperty.notes g ++ [] ++ droppedNotes args g ++ PyGlobal.Social.unsupported args g }

def model : GlobalModel := PyGlobal.model.forYear plan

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
