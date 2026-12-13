import CrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Costa Rica 2025: impuesto a las utilidades (1200)

Source: Ley 7092 (LIR), SINALEVI version 148972 (`world/.../cr/src/sinalevi/ley7092_v83.txt`).
* **art. 15 a)**: "Personas jurídicas: Treinta por ciento (30%)". The progressive small-company scale in art.15(b), subject to the annual gross-income ceiling,
  uses read official DE44772-H art.3 for2025 and DE45333-H art.3 for2026; first-six-year registration reductions remain unrepresented.
* **art. 59** (non-residents, same SINALEVI version): c) fees and personal services 25 % (Ley 9635); g) dividends
  15 % (5 % per arts. 18-19 cases, not modelled); h) interest and financial costs 15 % (Ley 10335 of 2022; 5.5 % to
  supervised foreign banks and group banks not modelled); j) technical-financial advice, patents, trademarks, franchises
  and royalties 25 %.
-/

namespace CrGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

/-- Ley 7092 art. 9 bis, Ley 9635 Transitorio XX & DE 43198-H Transitorios I & III (SINALEVI v139872):
net non-bank interest deduction cap as share of UAIIDA (EBITDA): FY 2020 (1st Ley 9635 period) uncapped;
2021-2022 30 %; 2023 28 %; 2024 26 %; 2025 24 % (2400 bp); 2026 22 % (2200 bp); 2027+ 20 % (2000 bp). -/
def interestCapFor (y : Nat) : Int :=
  if y ≥ 2027 then 2000 else if y == 2026 then 2200 else 2400

def regimeForYear (y : Nat) : CorpRegime :=
  { name := "Impuesto sobre las utilidades", sched := Schedule.flat 3000, interestCapBp := interestCapFor y }

def regime : CorpRegime := regimeForYear 2025

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

/-- Ley7092 art15(b), annual gross/net limits: DE44772-H art3 (2025), DE45333-H art3 (2026). -/
def smallRegime (y : Nat) : CorpRegime :=
  { name := "Impuesto sobre las utilidades",
    sched :=
      if y ≥ 2026 then Schedule.ofUpper [(5621000, 500), (8433000, 1000), (11243000, 1500)] 2000
      else Schedule.ofUpper [(5642000, 500), (8465000, 1000), (11286000, 1500)] 2000,
    interestCapBp := interestCapFor y }

def smallEligible (y : Nat) (co : Company) : Bool :=
  co.turnover > 0 && co.turnover ≤ (if y ≥ 2026 then 119174000 else 119629000)

def regimeFor (y : Nat) (co : Company) : CorpRegime :=
  if smallEligible y co then smallRegime y else regimeForYear y

def citStatute : String := "Ley 7092 art. 15 a) (30 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)",
    rules := [
      { kind := .interest, rateBp := 1500, statute := "Ley 7092 art. 59 h) (15 %)" },
      { kind := .royalty, rateBp := 2500, statute := "Ley 7092 art. 59 j) (25 %)" },
      { kind := .services, rateBp := 2500, statute := "Ley 7092 art. 59 c), j) (25 %)" },
      { kind := .dividend, rateBp := 1500, statute := "Ley 7092 art. 59 g) (15 %)" },
      { kind := .wages, rateBp := 1000, statute := "Ley 7092 art. 59 b) (10 %, salarios y remuneraciones por trabajo personal dependiente)" },
      { kind := .pension, rateBp := 1000, statute := "Ley 7092 art. 59 b) (10 %, pensiones y jubilaciones)" },
      { kind := .rent, rateBp := 1500, statute := "Ley 7092 art. 59 h) (15 %, arrendamientos de bienes de capital)" },
      { kind := .selfEmployment, rateBp := 2500, statute := "Ley 7092 art. 59 c) (25 %, honorarios, comisiones, dietas y otras prestaciones de servicios personales sin relación de dependencia)" } ] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citFor (y : Nat) : Family :=
  corpFamily "1200 Impuesto sobre las utilidades" (regimeFor y)
    (fun co => if smallEligible y co then s!"Ley 7092 art. 15 b); Decreto {if y ≥ 2026 then "45333-H" else "44772-H"} art. 3: gross-income ceiling; progressive 5 %, 10 %, 15 %, 20 %" else citStatute) wht (fun _ => [])

def citF : Family :=
  { citFor 2025 with run := fun args g prev => (citFor g.year).run args g prev }

/-- Ley 7092 art. 15 b), last paragraph (SINALEVI text): for the reduced scale of legal persons with gross income up to
the yearly ceiling, "Reglamentariamente, la Administración Tributaria podrá establecer las condiciones que se estimen
necesarias para prevenir o corregir el fraccionamiento artificioso de la actividad"; Código de Normas y Procedimientos
Tributarios art. 8 ("Cuando las formas jurídicas sean manifiestamente inapropiadas a la realidad de los hechos
gravados ... la ley tributaria se debe aplicar prescindiendo de tales formas") and art. 12 bis.
Company key `associatedCompanies`: a list of records {`profit`, `revenue`, `artificialSplit`}. The profit and gross
income of the records with `artificialSplit` true are added to the company's own, the regime (reduced scale or 30 %)
and the tax are found on the totals, and the company bears its share by profit; the excess over its own tax is booked
here. Without a flagged record nothing changes. -/
def associatedSplit (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let flagged := (TaxKernel.K.«associatedCompanies».arr co).toList.filter fun r => r.getObjValD TaxKernel.K.«artificialSplit».name == Lean.Json.bool true
  let other := isum (flagged.map fun r => max (TaxKernel.K.«profit».int r) 0)
  let otherRev := isum (flagged.map fun r => max (TaxKernel.K.«revenue».int r) 0)
  let own := max g.company.profit 0
  if other ≤ 0 || own ≤ 0 then [] else
  let t (p rev : Int) : Int :=
    let c : Company := { g.company with profit := p, turnover := rev }
    (regimeFor g.year c).citTax c
  let d := t (own + other) (g.company.turnover + otherRev) * own / (own + other) - t own g.company.turnover
  if d ≤ 0 then [] else
  [flatCharge .cit "Impuesto sobre las utilidades: actividad fraccionada entre sociedades vinculadas (art. 15 b))" d (base := own + other)
    (statute := "Ley 7092 art. 15 b) último párrafo; CNPT arts. 8, 12 bis: regime and tax found on the combined gross income and profit, borne by profit share")]

/-- L057 (reviewer D16 2026-12-12): the typed identity of the 1200 family (the 2026 plan's vacuity theorem is stated for the
family carrying it; `#guard`s in Y2026/Model.lean check it is the one family of that name). -/
def citFamilyId : FamilyId := ⟨"CrGlobal.Corporate.cit"⟩

def familiesBase0 : List Family := [{ citF with run := fun args g prev => citF.run args g prev ++ associatedSplit g, id := some citFamilyId }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "art. 8 g) lossesForward offset 100 % (3-yr / 5-yr expiry not tracked); art. 9 bis + Ley 9635 Tr. XX UAIIDA interest cap 24 % (2025) / 22 % (2026) applied to net interestExpense (supervised-bank & public-infrastructure exclusions and carry-forward not inputs)"
  ++ when (g.entity == .company) "small-company scale uses the annual gross-income ceiling; MEIC/MAG registration and first-six-year reductions (Ley 7092 art. 15 b), Ley N.° 10392 del 14 de noviembre de 2023 (Ley para ampliar la reducción del impuesto sobre la renta para las nuevas Mipymes de personas jurídicas y aplicar la reducción del impuesto a las nuevas Mipymes de personas físicas)) not inputs"
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind != .interest && p.kind != .royalty && p.kind != .services && p.kind != .dividend && p.kind != .wages && p.kind != .pension && p.kind != .rent && p.kind != .selfEmployment)) "payments abroad of a kind without a rule read get no withholding"
  ++ when (g.entity == .company) "art. 59: 5.5 % interest to supervised foreign banks, transport/communications 8.5 %, reinsurance 5.5 %, films/news 20 %, public shows 15 %, catch-all 30 % (art. 59 l) not separately modelled (arts. 18-19 5 % dividend tier repealed by Ley 9635)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 300000
#guard (smallRegime 2025).citTax { profit := 5642000 } == 282100
#guard (smallRegime 2026).citTax { profit := 5621000 } == 281050
#guard (smallRegime 2025).citTax { profit := 15200000 } == 1770350
#guard (smallRegime 2026).citTax { profit := 15200000 } == 1775150
#guard !smallEligible 2025 { turnover := 119629001 }
#guard smallEligible 2026 { turnover := 119174000 }
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .wages, amount := 1000000 } == 100000
#guard wht.amount { kind := .pension, amount := 1000000 } == 100000
#guard wht.amount { kind := .rent, amount := 1000000 } == 150000
#guard wht.amount { kind := .selfEmployment, amount := 1000000 } == 250000

-- Ley 7092 art. 9 bis + Ley 9635 Tr. XX + DE 43198-H Tr. I/III: 2025 24 % UAIIDA, 2026 22 % UAIIDA
-- profit 60M, net interest 40M -> ebitda 100M: 2025 cap 24M -> disallowed 16M -> taxable 76M -> CIT 22.8M;
-- 2026 cap 22M -> disallowed 18M -> taxable 78M -> CIT 23.4M.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regimeForYear 2025).interestDisallowed { profit := 60000000, interestExpense := 40000000 } == 16000000
#guard (regimeForYear 2026).interestDisallowed { profit := 60000000, interestExpense := 40000000 } == 18000000
#guard (regimeForYear 2025).citTax { profit := 60000000, interestExpense := 40000000 } == 22800000
#guard (regimeForYear 2026).citTax { profit := 60000000, interestExpense := 40000000 } == 23400000
-- Ley 7092 art. 8 g): 100 % loss offset up to taxable profit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regimeForYear 2025).citTax { profit := 10000000, lossesForward := 4000000 } == 1800000

/-- Ley 7092 art. 8 d): "No serán deducibles, por considerarlos asimilables a dividendos o participaciones sociales, los
intereses y otros gastos financieros pagados en favor de socios de sociedades de responsabilidad limitada"; art. 81 bis
(principio de libre competencia): operations with related parties are valued at the price independent parties would
agree. The 20 % limit of art. 9 bis is read from `interestExpense` elsewhere.
Company keys: `relatedLoanInterest` (interest paid to the owner or a related party, as deducted in the stated profit),
`relatedLoanPrincipal` and `marketInterestRateBp` (the ceiling rate the provision names, basis points a year);
`relatedLoanToSrlPartner` (true: the whole interest is not deductible).
The part not deductible is added back to the profit. Without the keys nothing changes. -/
def relatedInterestExcess (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let interest := max (TaxKernel.K.«relatedLoanInterest».int co) 0
  let principal := max (TaxKernel.K.«relatedLoanPrincipal».int co) 0
  if interest == 0 then 0 else
  if co.getObjValD TaxKernel.K.«relatedLoanToSrlPartner».name == Lean.Json.bool true then interest else
  let overRate : Int := match co.getObjVal? TaxKernel.K.«marketInterestRateBp».name with
    | .ok _ => if principal > 0 then max (interest - principal * max (TaxKernel.K.«marketInterestRateBp».int co) 0 / 10000) 0 else 0
    | _ => 0
  let thin : Int := 0
  min interest (overRate + thin)

/-- Código de Normas y Procedimientos Tributarios art. 8 ("Cuando las formas jurídicas sean manifiestamente inapropiadas a
la realidad de los hechos gravados ... la ley tributaria se debe aplicar prescindiendo de tales formas") and art.
12 bis (artificial acts take the tax consequences of the usual acts). A split made to sell the business as shares
is taxed as the sale of the business by the company. Company keys: `demergerHiddenReserves` (market value less tax
cost of the assets split off) and `demergerSaleArtificial` (true: the finding of arts. 8 and 12 bis). -/
def demergerGainTaxed (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  if co.getObjValD TaxKernel.K.«demergerSaleArtificial».name == Lean.Json.bool true then max (TaxKernel.K.«demergerHiddenReserves».int co) 0 else 0

def withRelatedInterest (g : CanonGlobal) : CanonGlobal :=
  let x := relatedInterestExcess g + demergerGainTaxed g
  if x == 0 then g
  else { g with company := { g.company with addBacks := g.company.addBacks + x } }

def families : List Family :=
  familiesBase0.map fun f => { f with run := fun args g prev => f.run args (withRelatedInterest g) prev }

end CrGlobal.Corporate
