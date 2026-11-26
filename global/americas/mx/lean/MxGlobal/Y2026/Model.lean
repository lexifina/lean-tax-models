import MxGlobal.Model
import MxGlobal.Y2026.Consumption
import MxGlobal.Y2026.Capital
import MxGlobal.Y2026.Social
import MxGlobal.Y2026.PitLine

/-!
# Mexico: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (DOF 22.12.2025 Acuerdo; LIEPS reform).

| 2025 family | 2026 |
|---|---|
| PIT | changed | tarifas art. 96/152 2026, UMA 2026, subsidio 2026 |
| 5121 excises | changed (Y2026/Consumption.lean): tobacco 200 % + $0.8516, flavoured drinks $3.0818; alcohol and fuels dropped C | LIEPS art. 2o I C), G) |
| others | unknown | |
-/

namespace MxGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((MxGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && ["IEPS (bebidas alcohólicas)", "IEPS (cerveza)", "IEPS (vino)"].contains ch.tax).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5120 ISAN" => .replace [MxGlobal.Y2026.Consumption.isanF26]
  | "5121 excises" => .replace (MxGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "1100 capital income and gains stacked on the 1.x model" => .replace [MxGlobal.Y2026.Capital.capF26]
  | "1100 ISR enajenación de inmuebles (LISR arts. 120, 121, 124)" => .replace [MxGlobal.Y2026.Capital.reF26]
  | "1100 ISR art. 129 (10 %): listed shares held 12 months or less" => .same "LISR art. 129 fr. I (10 %): LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx)"
  | "1200 Impuesto sobre la renta (personas morales)" => .same "LISR art. 9 (30 %) and the withholding on non-residents (arts. 140, 164, 166, 167): LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx)"
  | "2200 IMSS employer quotas" => .replace [MxGlobal.Y2026.Social.sscF26]
  | "3000 Impuesto sobre Nóminas (Ciudad de México)" =>
    .same "Código Fiscal CDMX art. 158 (nómina 4 %): mexico-mexico-city-law versions to 9.10.2026, last changed 1.1.2025"
  | "5200 tenencia (CDMX)" =>
    .same "Código Fiscal CDMX arts. 160, 161 BIS 2, 4, 5, 9, 10 (tenencia): last changed 2020 or earlier in mexico-mexico-city-law (versions to 9.10.2026); the 19.12.2025 decree touched only 161 BIS 7 and 16"
  | "Impuesto al Valor Agregado" =>
    .same "the Chamber of Deputies reform list of the LIVA (copy of 12.10.2026) shows the last reform at DOF 12-11-2021: arts. 1o, 2o-A, 9, 15, 20 unchanged in 2026 to 12.10.2026; a Paquete Económico 2027 reform after the capture (LISR was reformed DOF 13-11-2026) not checked: B."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LISR art. 96 tarifa 2026 (Anexo 8 RMF 2026, DOF 28.12.2025; UNAM transcription), art. 152 annual rows as monthly x 12 (B), UMA 2026 (INEGI, A), subsidio para el empleo 2026 (DOF 31.12.2025 via secondary); 1.x copy MxGlobal/Y2026/Pit (mxY2026); salario mínimo 2026 not read (2025 value)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "PwC WWTS Mexico (pages last reviewed 6.8.2026, after the 2026 tax reform, which touched IEPS, platforms and invoicing): there is no specific inheritance, estate or gift tax in Mexico; inheritances ..." }, { oecd := .salesTax, why := "bulk-touches: repo mexico-law constitucion: the versions of 2025-10-10, 2025-10-16, 2026-03-03, 2026-04-11, 2026-04-24, 2026-05-07, 2026-06-02, 2026-06-03, 2026-10-08 change 21 unit file(s), none ..." }, { oecd := .wealth, why := "bulk-touches: repo mexico-law constitucion: the versions of 2025-10-10, 2025-10-16, 2026-03-03, 2026-04-11, 2026-04-24, 2026-05-07, 2026-06-02, 2026-06-03, 2026-10-08 change 21 unit file(s), none ..." }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MEX, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribuciones de mejoras yield no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["Mexico 2026: kernel 2.10.0 dated model; family statuses in MxGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => MxGlobal.Y2026.Consumption.unsupported args g ++ MxGlobal.Capital.unsupported args g ++ MxGlobal.Corporate.unsupported args g ++ MxGlobal.Y2026.Social.unsupported26 g }

def model : GlobalModel := MxGlobal.Cover.wrapModel (MxGlobal.model0.forYear plan)

#guard (MxGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MxGlobal.Y2026

namespace MxGlobal
open TaxKernel TaxKernel.Global

/-- Mexico with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MxGlobal
