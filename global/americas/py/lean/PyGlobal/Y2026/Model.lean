import PyGlobal.Model
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Paraguay: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/py.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/py_cfg.json` (original configuration no longer present).
Owner citation/coverage updates: `owners/PY/bin/render_year_citations.py`,
input `owners/PY/inputs/year_citations.json`; all other generated content preserved.

| 2025 family | 2026 |
|---|---|
| VAT | unchanged (B, CIAT) | same |
| CIT | unchanged (B, CIAT) | same |
| PIT | same fixed IRP core; primary entry/band provisions reviewed; stated coverage gaps retained | same |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace PyGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PyGlobal.model.families.filter fun f => ["Impuesto al Valor Agregado", "1200 Impuesto a la Renta Empresarial (IRE)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["IRP: rentas y ganancias del capital (8 %)", "IPS aporte patronal"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto al Valor Agregado" => .same "Impuesto al Valor Agregado: rate unchanged for 2026 (research py.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)"
  | "1200 Impuesto a la Renta Empresarial (IRE)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Ley6380/2019 arts43,75,76; fixed provisions reviewed in the official DNIT text, Decreto3181/2019 and Decreto6515/2021, and current INR library on2026-11-26. IDU and INR follow the category-specific rule cited above; no annual indexed amount." else "; 2026: 1200 Impuesto a la Renta Empresarial (IRE): rate unchanged for 2026 (research py.json, CIAT tax-rate database, no 2025-26 measure on the rate: secondary, B)") } })
  | "5121 Impuesto Selectivo al Consumo" =>
    .replace [{ PyGlobal.Consumption.iscF with run := fun a g p =>
      ((PyGlobal.Consumption.iscF.run a g p).map (fun ch =>
        if ch.tax == PyGlobal.Consumption.dieselName || ch.tax == PyGlobal.Consumption.marineDieselName || ch.tax == PyGlobal.Consumption.zeroBeerName then ch else
          ch.citeYear 2026 "Decreto 3109/2019 Anexo arts. 8-9 (Decreto 8878/2023): the DNIT decree list read 2026-11-22 (decrees of 2025 and 2026) holds no change to the tobacco and drink rates (research c2025/py.json entry 3, B)")) }]
  | "2200 IPS employer contribution" =>
    .same "Ordinary employer total16.5% in2025/2026: Ley98/1992 art2/replacedDL1860art17(b),14%; Ley7446/2024 arts7,9,12/new17(bis),additional2.5%. OfficialGazette269,30December2024, effective31December2024; primary provisions read. No minimum wage amount or budget-allocation rate is substituted for the total contribution."
  | "4100 impuesto inmobiliario (Ley 125/91, Ley 6380/19)" => .same "PwC WWTS Paraguay (reviewed 19.10.2026, developments: e-invoicing only): impuesto inmobiliario 1 % / 0,5 % unchanged (reviewer R12, B) (kernel maintainer K2b)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ([PyGlobal.Capital.capF].map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Deloitte Paraguay Highlights 2026 (updated January 2026): IRP 8 % to PYG 50 m, 9 % to 150 m, 10 % above; dividends to residents 8 % (IDU), occasional capital gains of individuals 8 %; the PIT is unchanged for 2026 (R-earlier). Capital-income rules of Ley 6380/2019 as modelled. Built by withStack: replace with the 2026 PIT, never .same. (research B; builder B15: withStack family rebuilt on the 2026 PIT, which is .same)" } })
  | "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)" => .rework (fun f =>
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
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte Paraguay Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" As in the 2025 model. (builder B15)" }, { oecd := .salesTax, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check (grade B) (bulk builder)" }, { oecd := .wealth, why := "Absence heading: the cited provisions stand unchanged; that no new levy was enacted is not shown by this check (grade B) (bulk builder)" }] ++ [{ oecd := .transactions, why := "4400: no stamp tax and no real-estate transfer tax in 2026: PwC WWTS Paraguay (reviewed 19.10.2026; developments: e-invoicing only): 'There are no stamp taxes in Paraguay' (reviewer R12, B) (reviewer G1)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, PRY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The special paving contribution yields no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Paraguay 2026: kernel 2.10.0 dated model; family statuses in PyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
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
        let raw := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null
        if a.pension ≤ 0 || raw.getObjValD TaxKernel.K.«pyPensionNotIps».name == Lean.Json.bool true then none else
        some (charge .sscEmployee "IPS: cuota del beneficiario de jubilaciones y pensiones (6 %)" a.pension id
          (fun b => divR .halfUp (6 * b) 100) (event := s!"adult {i + 1}") (level := .social)
          (statute := "Decreto-Ley N° 1860/50 art. 17 inc. i) (Ley N° 98/1992 art. 2): 6 % of the pension paid by the Instituto de Previsión Social"))) }

/-- National Paraguay, tax year 2026: statutory family allowance (`Asignación Familiar` / `Bonificación Familiar`).
  - Statutory basis: **Ley N° 213/1993** (Código del Trabajo, promulgated 29-06-1993, in force 2026),
    official BACN text `https://www.bacn.gov.py/leyes-paraguayas/2608/ley-n-213-establece-el-codigo-del-trabajo`
    (SHA256 `f582cb8a324c6932af5f70b8e17bb4477cff9f653b83ea838b590078fe6f1a9b`):
    * Art. 261°: "todo trabajador tiene derecho a percibir una asignación equivalente al 5% (cinco por ciento) del
      salario mínimo por cada hijo matrimonial, extra-matrimonial o adoptivo."
    * Art. 262°: "(a) Que sea menor de diez y siete años cumplidos, y sin limitación de edad para el totalmente
      discapacitado físico o mental; (b) Que se halle bajo la patria potestad del trabajador; (c) Que su crianza y
      educación sea a expensas del beneficiario; y, (d) Que resida en el territorio nacional."
    * Art. 263°: "El derecho a la asignación familiar se extinguirá automáticamente respecto de cada hijo al
      desaparecer las condiciones previstas en el artículo anterior o por exceder el salario del beneficiario del
      200% (doscientos por ciento) del mínimo legal."
    * Art. 266°: "Si ambos progenitores trabajan en relación de dependencia, tendrá derecho a percibir asignación
      familiar uno de ellos, siempre que el salario mayor de cualquiera de ellos no exceda del límite fijado en el
      Artículo 263 de este Código."
    * Art. 268°: "La asignación familiar no forma parte del salario, a los efectos del pago de aguinaldo ni de las
      imposiciones hechas en concepto de seguridad social. Ella no puede ser cedida ni embargada."
    * Art. 269°: "Se abonará la asignación familiar simultáneamente con el salario y en forma íntegra."
  - 2026 indexed statutory minimum wages (official MTESS decrees held in `owners/PY/law/`):
    * H1 2026 (Jan–Jun 2026): **Decreto N° 4122/2025** Art. 2° (effective 1 Jul 2025 – 30 Jun 2026),
      `https://www.mtess.gov.py/wp-content/uploads/2025/12/DECRETO-N%C2%B0-4122-SALARIO-MINIMO-2025.pdf`
      (SHA256 `b088becff56118299805eed290f67b803cb816ec488af025a3fdeab86a67a788`):
      "salario mínimo legal vigente a partir del 1 de julio de 2025 en dos millones ochocientos noventa y nueve mil
      cuarenta y ocho guaraníes (G. 2.899.048)".
      5% monthly = 144,952 PYG (6 months = 869,712 PYG); 200% monthly annualized (× 12) = 69,577,152 PYG.
    * H2 2026 (Jul–Dec 2026): **Decreto N° 6225/2026** Art. 2° (effective 1 Jul 2026),
      `https://www.mtess.gov.py/wp-content/uploads/2026/06/DECRETO-N%C2%B0-6225-SALARIO-MINIMO-2026.pdf`
      (SHA256 `c3b10cd8311a0c71c2ec18acb34fcc39d658f52a573d2305f86bfb65bc33f6b8`), confirmed by MTESS
      `https://www.mtess.gov.py/?p=36362` (6 Jul 2026: "la bonificación familiar prevista en el Código Laboral
      asciende a Gs. 152.200 por cada hijo ... siempre que su remuneración no supere dos salarios mínimos,
      equivalente a Gs. 6.088.000"):
      "salario mínimo legal vigente para actividades diversas no especificadas, a partir del 1 de julio de 2026, en
      la suma de guaraníes tres millones cuarenta y cuatro mil (G. 3.044.000)".
      5% monthly = 152,200 PYG (6 months = 913,200 PYG); 200% monthly annualized (× 12) = 73,056,000 PYG.
  - Conditions map:
    * Dependent employment wage > 0 (Arts. 261, 266): modelled (`pos a.wages + PyGlobal.Personal.wageFor g i > 0`).
    * Salary ceiling ≤ 200% MW and dual-earner single award tested on higher dependent wage (Arts. 263, 266): modelled.
    * Qualifying child age < 17 or totally disabled without age limit (Art. 262(a)): modelled (`c.age < 17`, or child
      flags `disabled` / `totalDisability`).
    * National territory residence (Art. 262(d)): modelled (excludes explicit non-resident household/adults/children;
      defaults to PY resident when unstated, matching existing `PyGlobal` convention).
    * Parental authority, maintenance at worker's expense, documentary proof, mid-year suspension/proration
      (Arts. 262(b)–(c), 264, 265, 267): not modelled (steady-state full-year household convention).
  - Note on IRP dependent children (Ley N° 6380/2019 Arts. 64–65): IRP provides no standard/fixed per-child deduction
    or credit; documented personal and `familiares a cargo` expenses are already supported via `pyDeductibleExpenses`
    in `PyTax/Basic.lean` (default 0 when unstated). -/
def bonificacionMwH1_26 : Int := 2899048
def bonificacionMwH2_26 : Int := 3044000
def bonificacionCapH1_26 : Int := 2 * bonificacionMwH1_26 * 12
def bonificacionCapH2_26 : Int := 2 * bonificacionMwH2_26 * 12
def bonificacionMonthlyH1_26 : Int := divR .halfUp (5 * bonificacionMwH1_26) 100
def bonificacionMonthlyH2_26 : Int := divR .halfUp (5 * bonificacionMwH2_26) 100

private def isNonResidentObj (obj : Lean.Json) : Bool :=
  let nrTrue := obj.getObjValD TaxKernel.K.«nonResident».name == Lean.Json.bool true
  let resFalse := obj.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false
  let taxResFalse := obj.getObjValD TaxKernel.K.«taxResident».name == Lean.Json.bool false
  let foreignCountry :=
    match (obj.getObjValD TaxKernel.K.«residenceCountry».name).getStr?.toOption with
    | some s =>
      let t := s.trimAscii.toString.toUpper
      t != "" && t != "PY"
    | none => false
  let zeroMonths :=
    match obj.getObjVal? TaxKernel.K.«residentMonths».name with
    | .ok (.num n) => n.toString == "0"
    | _ => false
  nrTrue || resFalse || taxResFalse || foreignCountry || zeroMonths

def bonificacionPerChild26 (maxDepWage : Int) : Int :=
  if maxDepWage ≤ 0 then 0
  else
    (if maxDepWage ≤ bonificacionCapH1_26 then 6 * bonificacionMonthlyH1_26 else 0) +
    (if maxDepWage ≤ bonificacionCapH2_26 then 6 * bonificacionMonthlyH2_26 else 0)

def bonificacionFamiliarAmount26 (g : CanonGlobal) : Option Int :=
  if g.companyOnly || isNonResidentObj g.raw || isNonResidentObj g.household.raw then none
  else
    let adultsRaw :=
      let a := TaxKernel.K.«adults».arr g.raw
      if a.isEmpty then TaxKernel.K.«adults».arr g.household.raw else a
    let depEntries :=
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let w := pos a.wages + PyGlobal.Personal.wageFor g i
        if w > 0 then some (w, isNonResidentObj (adultsRaw.toList.getD i Lean.Json.null)) else none
    if depEntries.isEmpty || depEntries.all (fun (_, nr) => nr) then none
    else
      let maxDepWage := depEntries.foldl (fun acc (w, _) => max acc w) 0
      let perChild := bonificacionPerChild26 maxDepWage
      if perChild ≤ 0 then none
      else
        let childrenRaw :=
          let c := TaxKernel.K.«children».arr g.raw
          if c.isEmpty then TaxKernel.K.«children».arr g.household.raw else c
        let eligibleChildren :=
          (g.household.children.zipIdx.filter fun (c, i) =>
            let cj := childrenRaw.toList.getD i Lean.Json.null
            let disabled :=
              cj.getObjValD TaxKernel.K.«disabled».name == Lean.Json.bool true ||
              cj.getObjValD TaxKernel.K.«totalDisability».name == Lean.Json.bool true
            !isNonResidentObj cj && (c.age < 17 || disabled)).length
        if eligibleChildren == 0 then none
        else some (Int.ofNat eligibleChildren * perChild)

def bonificacionFamiliarRule26 : BenefitRule :=
  { name := "Asignación familiar (bonificación familiar)",
    statute := "Ley N° 213/1993 (Código del Trabajo) arts. 261–263, 266, 268–269; Decretos N° 4122/2025 (H1 MW G. 2.899.048) y N° 6225/2026 (H2 MW G. 3.044.000): 5% of monthly minimum wage per qualifying child under age 17 (or totally disabled) when dependent wage ≤ 200% of minimum wage",
    amount := bonificacionFamiliarAmount26 }

def modelPreBenefits : GlobalModel :=
  { PyGlobal.model.forYear plan with
    families := (PyGlobal.model.forYear plan).families ++ [ipsPensionerFamily26] }

def model : GlobalModel :=
  modelPreBenefits.withBenefits [bonificacionFamiliarRule26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bonificacionCapH1_26 == 69577152
#guard bonificacionCapH2_26 == 73056000
#guard bonificacionMonthlyH1_26 == 144952
#guard bonificacionMonthlyH2_26 == 152200
#guard bonificacionPerChild26 0 == 0
#guard bonificacionPerChild26 40000000 == 1782912
#guard bonificacionPerChild26 69577152 == 1782912
#guard bonificacionPerChild26 69577153 == 913200
#guard bonificacionPerChild26 73056000 == 913200
#guard bonificacionPerChild26 73056001 == 0
#guard bonificacionPerChild26 80000000 == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x pitOf), never reused by .same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((PyGlobal.model.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [PyGlobal.Capital.capF.name]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Impuesto a la Renta Empresarial (IRE)", "1100 IRP rentas y ganancias del capital (Ley 6380 arts. 56, 59, 60)"].all fun n => (PyGlobal.model.families.filter (·.name == n)).length == 1
section O5BPins
private def o5bT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
-- provenance: statute (DL 1860/50 art. 17 i) as in Ley 98/1992 art. 2: "6% ... del monto de los respectivos beneficios":
-- 12 345 678 x 6 % = 740 740,68 -> 740 741 (half-up))
#guard (ipsPensionerFamily26.run [] (o5bT "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":70,\"pension\":12345678}]}}") []).map (·.due) == [740741]
-- provenance: statute (Código del Trabajo arts. 261-262 a): "menor de diez y siete años cumplidos": child aged 16 qualifies,
-- 5 % of the minimum wage x 6 + x 6 = 144 952 x 6 + 152 200 x 6 = 1 782 912; child aged 17 does not)
#guard bonificacionFamiliarAmount26 (o5bT "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":30000000}],\"children\":[{\"age\":16}]}}") == some 1782912
#guard bonificacionFamiliarAmount26 (o5bT "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":30000000}],\"children\":[{\"age\":17}]}}") == none
end O5BPins
end PyGlobal.Y2026

namespace PyGlobal
open TaxKernel TaxKernel.Global

/-- Paraguay with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PyGlobal
