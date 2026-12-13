import PeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import PeGlobal.FamilyIds

/-!
# Peru 2025: impuesto a la renta de tercera categoría and non-domiciled withholding (1200)

Source: TUO de la Ley del Impuesto a la Renta, SUNAT chapters (`world/.../pe/src/capvii.txt`, the 1.x builder's copy).
* **art. 55**: "la tasa de veintinueve coma cincuenta por ciento (29,50%)".
* **art. 56** (non-domiciled legal persons): dividends "cinco por ciento (5%)"; d) "Regalías: treinta por ciento
  (30%)"; interest 30 % (4,99 % for qualifying foreign loans: flagged).

Company service payments: TUO LIR arts. 56 f), 56 j), 76 and Reglamento art. 4-A c), read in official SUNAT PDFs: other Peruvian-source company income 30 %; qualifiedTechnicalAssistance supplies the technical-assistance definition, Peruvian use and any required audit report for 15 %. Individual service categories remain uncomputed separately.

Sources: https://www.sunat.gob.pe/legislacion/renta/ley/capvii.pdf ; https://www.sunat.gob.pe/legislacion/renta/ley/capx.pdf ; https://www.sunat.gob.pe/legislacion/renta/regla/cap2.pdf .
-/

namespace PeGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def regime : CorpRegime :=
  { name := "Impuesto a la renta (tercera categoría)", sched := Schedule.flat 2950 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "TUO LIR art. 55 (29,5 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 500, statute := "TUO LIR art. 56 (5 %)" }, { kind := .royalty, rateBp := 3000, statute := "TUO LIR art. 56 d) (30 %)" }, { kind := .interest, rateBp := 3000, statute := "TUO LIR art. 56 (30 %; 4,99 % qualifying loans not modelled)" }, { kind := .services, rateBp := 1500, statute := "TUO LIR art. 56 f) (D. Leg. 1120): asistencia técnica 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- The flag supplies the statutory service definition, Peruvian use and any required audit report. -/
def whtFor (co : Company) : Wht :=
  { wht with rules := wht.rules.flatMap fun r =>
      if r.kind == .services then
        [{ r with toCompany := some false },
         if co.flags.contains "qualifiedTechnicalAssistance" then
           { r with toCompany := some true, rateBp := 1500, statute := "TUO LIR art. 56 f), art. 76; Reglamento art. 4-A c): qualifying technical assistance 15 %; statutory conditions supplied" }
         else
           { r with toCompany := some true, rateBp := 3000, statute := "TUO LIR art. 56 j), art. 76: other Peruvian-source company service income 30 %" }]
      else [r] }

def citFamilyFor (selected : Wht) : Family := corpFamily "1200 Impuesto a la renta (tercera categoría)" (fun _ => regime) (fun _ => citStatute) selected (fun _ => [])

/- G-gft2-PE (30 Nov 2026). Régimen Especial del Impuesto a la Renta, TUO LIR capítulo XV (SUNAT
legislacion/renta/ley/capxv.pdf, read 30 Nov 2026). Art. 117: "Podrán acogerse al Régimen Especial las personas
naturales, sociedades conyugales, sucesiones indivisas y personas jurídicas, domiciliadas en el país"; art. 118 a)
(i): not when "en el transcurso de cada ejercicio gravable el monto de sus ingresos netos superen los S/. 525,000.00";
(iv) not with more than 10 persons employed; art. 120 a): "pagarán una cuota ascendente a 1.5% (uno punto cinco por
ciento) de sus ingresos netos mensuales provenientes de sus rentas de tercera categoría", b) "tiene carácter
cancelatorio". An option, so applied only when `company.flags` holds "peRER" or "smallBusinessElected", net revenue
(turnover) within S/ 525 000 and employees not above 10, in place of the 29,5 %. Not distinguished: the art. 118 a)
(ii)-(iii) limits (fixed assets S/ 126 000, purchases S/ 525 000) and the art. 118 b) excluded activities. The Régimen
MYPE Tributario (D. Leg. 1269, also an option) is not modelled: its text is not held. -/
def rerApplies (g : CanonGlobal) : Bool :=
  (g.company.flags.contains "peRER" || g.company.flags.contains "smallBusinessElected")
    && decide (0 < g.company.turnover) && decide (g.company.turnover ≤ 525000)
    && decide (g.company.employees ≤ 10)
    && !(g.raw.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false)

def rerCharge (g : CanonGlobal) : Charge :=
  charge .cit "Impuesto a la renta (Régimen Especial)" g.company.turnover id (fun x => divR .down (150 * pos x) BP)
    (statute := "TUO LIR arts. 117, 118 a), 120 (Régimen Especial: 1,5 % of net revenue, elected; net revenue up to S/ 525 000)")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (150 * pos 500000) BP == 7500

-- TUO LIR art. 122 (mod. D. Leg. 1269, vig. 1.1.2017): cuotas RER (1,5 %) anteriores al mes de superación tienen carácter cancelatorio.
def rerPriorRevenue (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  if (g.company.flags.contains "peRER" || g.company.flags.contains "smallBusinessElected")
      && decide (g.company.turnover > 525000)
      && decide (g.company.employees ≤ 10)
      && !(g.raw.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false) then
    min (max (TaxKernel.K.«peRerPriorRevenue».int co) 0) 525000
  else 0

def rerPriorProfit (g : CanonGlobal) : Int :=
  if rerPriorRevenue g == 0 then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  max (TaxKernel.K.«peRerPriorProfit».int co) 0

def rerPriorCharge (rev : Int) : Charge :=
  charge .cit "Impuesto a la renta (Régimen Especial, meses previos)" rev id (fun x => divR .down (150 * pos x) BP)
    (statute := "TUO LIR arts. 118 a), 120, 122 (cuotas RER de 1,5 % anteriores al mes de superación con carácter cancelatorio)")

def citF : Family := Family.withFamilyId (
  let standard := citFamilyFor wht
  { standard with run := fun a g p =>
      if g.entity == .company && rerApplies g then [rerCharge g] ++ (whtFor g.company).charges g.company
      else
        let priorRev := rerPriorRevenue g
        if priorRev > 0 then
          let gPost := { g with company := { g.company with profit := pos (g.company.profit - rerPriorProfit g) } }
          [rerPriorCharge priorRev] ++ (citFamilyFor (whtFor gPost.company)).run a gPost p
        else (citFamilyFor (whtFor g.company)).run a g p }) PeGlobal.FamilyIds.fam1200ImpuestoALaRentaTerceraCategoria

def familiesBase0 : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "Régimen MYPE Tributario (D. Leg. 1269) not modelled; Régimen Especial applied only when elected (flag peRER or smallBusinessElected), without the fixed-asset, purchases and excluded-activity tests of art. 118"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "TUO LIR: company services are treated as other Peruvian-source income (art. 56 j), 30 %); qualifiedTechnicalAssistance asserts every company service payment satisfies art. 56 f), Reglamento art. 4-A c), Peruvian use and the audit-report requirement above 140 UIT; individual service categories and foreign-source services are not separately computed"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 295000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 50000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 300000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

/-- TUO de la Ley del Impuesto a la Renta art. 32-A a): "Las normas de precios de transferencia serán de aplicación a las
transacciones realizadas por los contribuyentes del impuesto con sus partes vinculadas"; art. 32 num. 4: the value is
that of independent parties. Interest paid to the owner above the market rate is adjusted to market value (the limit
of art. 37 a) num. 1, 30 % of the EBITDA of the previous year above 2,500 UIT of income, is not computed here).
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

/-- TUO de la Ley del Impuesto a la Renta art. 105-A num. 1 (sunat.gob.pe text): after an escisión "se presume, sin admitir
prueba en contrario, que ... La sociedad o empresa que adquiere uno o más bloques patrimoniales escindidos por otra,
genera renta gravada por la diferencia entre el valor de mercado y el costo computable de los activos recibidos", if the
shareholders transfer more than 50 % of the shares issued to them up to the close of the year after the split.
Company keys: `demergerHiddenReserves` (market value less tax cost of the assets received) and
`demergedSharesSoldBp` (the share of those shares transferred in that period, basis points): above 5000 the
difference is taxed income of the company. -/
def demergerGainTaxed (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  if TaxKernel.K.«demergedSharesSoldBp».int co > 5000 then max (TaxKernel.K.«demergerHiddenReserves».int co) 0 else 0

def withRelatedInterest (g : CanonGlobal) : CanonGlobal :=
  let x := relatedInterestExcess g + demergerGainTaxed g
  if x == 0 then g
  else { g with company := { g.company with addBacks := g.company.addBacks + x } }

def families : List Family :=
  familiesBase0.map fun f => { f with run := fun args g prev => f.run args (withRelatedInterest g) prev }

end PeGlobal.Corporate
