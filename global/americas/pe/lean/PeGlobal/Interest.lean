import PeGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Peru: interest received by a domiciled natural person from a resident company, 2025 and 2026

SUNAT, TUO LIR (D.S. 179-2004-EF), official chapter PDFs checked 2026-11-26:
* Art. 24(a), https://www.sunat.gob.pe/legislacion/renta/ley/capv.pdf:
  "Los intereses originados en la colocación de capitales" are second-category income.
* Art. 36, https://www.sunat.gob.pe/legislacion/renta/ley/capvi.pdf:
  "se deducirá por todo concepto el veinte por ciento (20%) del total de la renta bruta".
* Art. 52-A, https://www.sunat.gob.pe/legislacion/renta/ley/capvii.pdf:
  "seis coma veinticinco por ciento (6,25%) sobre sus rentas netas del capital".
* Art. 19(i), https://www.sunat.gob.pe/legislacion/renta/ley/capiv.pdf:
  "interés ... que se pague con ocasión de un depósito o imposición conforme con la Ley General del Sistema Financiero"
  is exempt through 2026. The `bank` payer or `deposit` fact keeps it outside this rule.

The four PDFs are held in `pe/law/` and their 2026-11-26 responses matched the held copies byte for byte.
This rule covers an ordinary loan to a resident company; other debt-instrument classes, including `sovereignBond`, are outside this profile.
-/

namespace PeGlobal.Interest
open TaxKernel TaxKernel.Global Lean

def companyInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let domiciled := (TaxKernel.K.«adults».arr g.household.raw).toList.all (fun a => TaxKernel.K.«resident».bool a true)
  if g.entity == .company || g.household.interest ≤ 0 || !domiciled ||
      TaxKernel.K.«payer».str p != "company" || !TaxKernel.K.«payerResident».bool p false ||
      TaxKernel.K.«deposit».bool p false || TaxKernel.K.«sovereignBond».bool p false then [] else
    [charge .pit "Impuesto a la renta de segunda categoría (intereses)" (pos g.household.interest)
      (fun b => b - divR .down (2000 * b) BP)
      (fun net => divR .halfUp (625 * net) BP)
      (event := "resident company interest")
      (statute := "LIR arts. 24(a), 36 (20% deduction), 52-A (6.25% of net); art. 19(h), (i) exclusions; 2025 and 2026")]


/-- LIR24(a),36,52-A and72: the same personal private-loan rule on an additional
income receipt. LIR57(d): "Las demás rentas se imputan al ejercicio gravable
en que se perciban." Current official chaptersVIII/X read26November2026;
URLs/hashes/versions and both-year conditions in owners/PE/interest_items/LAW.json.
The existing payer attributes classify an ordinary resident-company loan;
bank deposits, other debt instruments, foreign/business income and already
withheld tax need their own treatment. This is liability before settlement. -/
def ordinaryAdditional (g : CanonGlobal) (i : Income) (raw : Json) : Bool :=
  let adult := ((TaxKernel.K.«adults».arr g.household.raw)[i.person]?).getD Json.null
  let date := TaxKernel.K.«date».str raw
  g.entity != .company && (g.year == 2025 || g.year == 2026)
    && i.kind == .interest && i.amount > 0 && !i.foreign && i.withheld == 0
    && i.person < g.household.adults.length
    && TaxKernel.K.«resident».bool g.raw true && TaxKernel.K.«resident».bool g.household.raw true
    && TaxKernel.K.«resident».bool adult true && TaxKernel.K.«taxResident».bool adult true
    && TaxKernel.K.«payer».str raw == "company" && TaxKernel.K.«payerResident».bool raw false
    && !TaxKernel.K.«deposit».bool raw false && !TaxKernel.K.«sovereignBond».bool raw false
    && (date == "" || (PeGlobal.Consumption.peDate date && date.startsWith s!"{g.year}-"))

def additionalCompanyInterest (g : CanonGlobal) : List Charge :=
  g.incomes.zipIdx.filterMap fun (i,n) =>
    let raw := ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null
    if !ordinaryAdditional g i raw then none else
    some (charge .pit "Impuesto a la renta de segunda categoría (additional loan interest)" i.amount
      (fun b => b - divR .down (2000 * b) BP)
      (fun net => divR .halfUp (625 * net) BP)
      (event := s!"income {n + 1}, person {i.person + 1}, received in {g.year}")
      (statute := "SUNAT TUO LIR arts24(a),36 (20% deduction),52-A/72 (6.25% of net, final withholding),57(d) (receipt basis); art19(i) financial-deposit exemption. Current official chapters read26November2026; both2025/2026. Ordinary personal loan from resident company; before withholding settlement."))

def additionalNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
  if g.incomes.zipIdx.any (fun (i,n) => i.kind == .interest && i.amount != 0 &&
    !ordinaryAdditional g i (((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null)) then
    ["Additional interest outside ordinary resident-company personal-loan scope: payer/residence/instrument/receipt-year/adult/withheld facts need separate treatment. No additional charge computed for those records; financial deposits and other debt classes are not certified by this loan rule."]
  else []

/-- Interest paid by a company outside Peru to a domiciled person (2 Dec 2026). LIR art. 51: «Los contribuyentes
domiciliados en el país sumarán y compensarán entre sí los resultados que arrojen sus fuentes productoras de renta
extranjera, y únicamente si de dichas operaciones resultara una renta neta, la misma se sumará a la renta neta del
trabajo»; art. 53: the scale (8 %, 14 %, 17 %, 20 %, 30 %) applies «a la suma de su renta neta del trabajo y la renta
de fuente extranjera a que se refiere el artículo 51°». The art. 46 deductions (7 UIT) belong to fourth- and
fifth-category income only, so the charge is the scale on net work income plus the interest, less the scale on net
work income. The aggregate is split equally between two adults as the other aggregates are. Art. 51-A expenses and
the art. 88(e) credit are not computed here. -/
def foreignCompanyInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let c := g.household
  let domiciled := (TaxKernel.K.«adults».arr c.raw).toList.all (fun a => TaxKernel.K.«resident».bool a true)
  let abroad := match p.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false
  if g.entity == .company || c.interest ≤ 0 || !domiciled || TaxKernel.K.«payer».str p != "company" || !abroad then [] else
  let shares : List Int := if c.adults.length == 2 then [half1 c.interest, half2 c.interest] else [c.interest]
  let extra := (c.int? "peDeductibleExpenses").getD 0
  let delta := sumInts (((c.adults.zip shares).zipIdx).map fun ((a, i), k) =>
    let claim := if k == 0 then extra else 0
    if g.year ≥ 2026 then
      let net := (PeTax26.person a.wages a.pension a.selfEmployment 0 0 claim).netWork
      PeTax26.art53.tax { mode := .halfUp, step := 1 } (net + pos i) - PeTax26.art53.tax { mode := .halfUp, step := 1 } net
    else
      let net := (PeTax.person a.wages a.pension a.selfEmployment 0 0 claim).netWork
      PeTax.art53.tax { mode := .halfUp, step := 1 } (net + pos i) - PeTax.art53.tax { mode := .halfUp, step := 1 } net)
  [charge .pit "Impuesto a la renta (renta de fuente extranjera: intereses)" (pos c.interest) (fun b => b) (fun _ => delta)
    (event := "foreign company interest")
    (statute := "LIR arts. 51, 53: renta neta de fuente extranjera sumada a la renta neta del trabajo, escala progresiva acumulativa (2025 y 2026)")]

def family : Family :=
  { name := "1100 resident company interest", covers := [.pit], run := fun _ g _ => companyInterest g ++ additionalCompanyInterest g ++ foreignCompanyInterest g }

def withInterest (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ additionalNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withInterest d.base, years := d.years.map withInterest }

end PeGlobal.Interest
