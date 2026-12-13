import EsGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ES 2026: Impuesto sobre Sociedades (1200), LIS DT 44.ª 2 (builder 2, y2026 S3)

Source: spain-law `estatal/ley/2014/BOE-A-2014-12328/dt-6.md` at HEAD (commit 57854db040, 2026-11-05), the LIS
disposición transitoria cuadragésima cuarta, apartado 2: "Con efectos para los períodos impositivos que se inicien
dentro del año 2026": a) entities with a cifra de negocios of the previous period "inferior a 1 millón de euros": 19 %
"entre 0 y 50.000 euros", 21 % on the rest (2025: 21 % / 22 %); b) entidades de reducida dimensión (art. 101) 23 %
(2025: 24 %). Art. 29.1 (25 %), art. 26.1 and art. 21 as in the 2025 model (research `y2026/research/es.json` entry 6:
no 2025-26 amending norm touches them; RESEARCH_ERRATA 2026-11-22). The withholding part (TRLIRNR) is unchanged.
The tax year 2026 is the period starting in 2026 (the line's `year`).
-/

namespace EsGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global EsGlobal.Corporate

def cit26 : CorpRegime := { cit with smallSched := Schedule.ofList [(0, 1900), (50000, 2100)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit26_valid : TaxKernel.Global.CorpRegime.wf cit26 = true := by decide
def citErd26 : CorpRegime := { citErd with sched := Schedule.flat 2300, smallSched := Schedule.flat 2300 }

-- provenance: property (well-formedness of the parameter record)
theorem citErd26_valid : TaxKernel.Global.CorpRegime.wf citErd26 = true := by decide
def citFor26 (t : Int) : CorpRegime := if 1000000 ≤ t ∧ t < 10000000 then citErd26 else cit26

/-- Ley 27/2014 art. 5.2 (entidad patrimonial: more than half of the assets are securities or assets not used in an
economic activity), art. 29.1 (the reduced rates do not apply "cuando la entidad tenga la consideración de entidad
patrimonial") and art. 101.1 (the small-entity regime excludes it): company flag `entidadPatrimonial` gives the general
rate of 25 % whatever the turnover. -/
def citPatrimonial26 : CorpRegime := { cit26 with smallSched := cit26.sched }

-- provenance: property (well-formedness of the parameter record)
theorem citPatrimonial26_valid : TaxKernel.Global.CorpRegime.wf citPatrimonial26 = true := by decide

def citStatute26 : String := "Ley 27/2014 art. 29.1 (25 %), DT 44.ª 2 a) (periods starting in 2026: 19 % / 21 % microempresas), 2 b) (23 % entidades de reducida dimensión, art. 101: cifra de negocios < 10 millones), art. 26.1 (70 %, 1 millón), art. 21 (exención 95 %); spain-law dt-6.md at HEAD (2026-11-05)"

set_option linter.unusedVariables false in
def familiesBase0 : List Family :=
  [{ name := "1200 Impuesto sobre Sociedades", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(if g.company.flags.contains "entidadPatrimonial" then citPatrimonial26 else citFor26 g.company.turnover).citCharge g.company
           (citStatute26 ++ (if g.company.flags.contains "entidadPatrimonial" then "; art. 5.2, art. 29.1 and art. 101.1: entidad patrimonial, general rate 25 %" else ""))] else [])
       ++ (if g.entity == .company then p10esSw.charges g else []) }]

-- microempresa: 2026 19 % / 21 %, the same case through the 2025 definitions 21 % / 22 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citFor26 500000).citTax { profit := 100000, turnover := 500000 } == 20000
#guard (citFor 500000).citTax { profit := 100000, turnover := 500000 } == 21500
#guard (citFor26 999999).citTax { profit := 40000, turnover := 999999 } == 7600
-- reducida dimensión: 23 % (2025: 24 %); boundary at 1 millón and 10 millones
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citFor26 1000000).citTax { profit := 100000, turnover := 1000000 } == 23000
#guard (citFor 1000000).citTax { profit := 100000, turnover := 1000000 } == 24000
#guard (citFor26 5000000).citTax { profit := 1000000, turnover := 5000000 } == 230000
#guard (citFor 5000000).citTax { profit := 1000000, turnover := 5000000 } == 240000
#guard (citFor26 10000000).citTax { profit := 1000000, turnover := 10000000 } == 250000
#guard (citFor 10000000).citTax { profit := 1000000, turnover := 10000000 } == 250000

/-- Ley 27/2014 del Impuesto sobre Sociedades art. 18.1: "Las operaciones efectuadas entre personas o entidades vinculadas
se valorarán por su valor de mercado"; art. 18.11 a): the difference in favour of the partner "se considerará como
retribución de fondos propios para la entidad y como participación en beneficios para el socio". Interest paid to a
partner above the market rate is not a deductible expense (the 30 % limit of art. 16 and the partner's side, LIRPF
art. 46 a), are not computed here).
Company keys: `relatedLoanInterest` (interest paid to the owner or a related party, as deducted in the stated profit),
`relatedLoanPrincipal` and `marketInterestRateBp` (the ceiling rate the provision names, basis points a year).
The part not deductible is added back to the profit. Without the keys nothing changes. -/
def relatedInterestExcess (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let interest := max (TaxKernel.K.«relatedLoanInterest».int co) 0
  let principal := max (TaxKernel.K.«relatedLoanPrincipal».int co) 0
  if interest == 0 then 0 else
  let overRate : Int := match co.getObjVal? TaxKernel.K.«marketInterestRateBp».name with
    | .ok _ => if principal > 0 then max (interest - principal * max (TaxKernel.K.«marketInterestRateBp».int co) 0 / 10000) 0 else 0
    | _ => 0
  let thin : Int := 0
  min interest (overRate + thin)

def withRelatedInterest (g : CanonGlobal) : CanonGlobal :=
  if relatedInterestExcess g == 0 then g
  else { g with company := { g.company with addBacks := g.company.addBacks + relatedInterestExcess g } }

def families : List Family :=
  familiesBase0.map fun f => { f with run := fun args g prev => f.run args (withRelatedInterest g) prev }

-- provenance: statute (Ley 27/2014 art. 18.1 "por su valor de mercado"; market interest = principal x rate bp / 10000: 12345679 x 300 / 10000 = 370370.37 -> 370370 (truncated); excess not deductible 500000 - 370370 = 129630)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":4425000,\"profit\":885000,\"relatedLoanInterest\":500000,\"relatedLoanPrincipal\":12345679,\"marketInterestRateBp\":300}}" with | .ok j => (match parseGlobal j with | .ok g => relatedInterestExcess g == 129630 | .error _ => false) | .error _ => false)

end EsGlobal.Y2026.Corporate
