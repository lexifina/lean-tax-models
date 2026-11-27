import PeGlobal.Y2026.Model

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

The four PDFs are and their 2026-11-26 responses matched the copies byte for byte.
This rule covers an ordinary loan to a resident company; other debt-instrument classes, including `sovereignBond`, are outside this profile.
-/

namespace PeGlobal.Interest
open TaxKernel TaxKernel.Global Lean

def companyInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD "incomePayers").getObjValD "interest"
  let domiciled := (arrField g.household.raw "adults").toList.all (fun a => boolField a "resident" true)
  if g.entity == .company || g.household.interest ≤ 0 || !domiciled ||
      strField p "payer" != "company" || !boolField p "payerResident" false ||
      boolField p "deposit" false || boolField p "sovereignBond" false then [] else
    [charge .pit "Impuesto a la renta de segunda categoría (intereses)" (pos g.household.interest)
      (fun b => b - divR .down (2000 * b) BP)
      (fun net => divR .halfUp (625 * net) BP)
      (event := "resident company interest")
      (statute := "LIR arts. 24(a), 36 (20% deduction), 52-A (6.25% of net); art. 19(h), (i) exclusions; 2025 and 2026")]


/-- LIR24(a),36,52-A and72: the same personal private-loan rule on an additional
income receipt. LIR57(d): "Las demás rentas se imputan al ejercicio gravable
en que se perciban." Current official chaptersVIII/X read26November2026;
URLs/hashes/versions and both-year conditions
The existing payer attributes classify an ordinary resident-company loan;
bank deposits, other debt instruments, foreign/business income and already
withheld tax need their own treatment. This is liability before settlement. -/
def ordinaryAdditional (g : CanonGlobal) (i : Income) (raw : Json) : Bool :=
  let adult := ((arrField g.household.raw "adults")[i.person]?).getD Json.null
  let date := strField raw "date"
  g.entity != .company && (g.year == 2025 || g.year == 2026)
    && i.kind == .interest && i.amount > 0 && !i.foreign && i.withheld == 0
    && i.person < g.household.adults.length
    && boolField g.raw "resident" true && boolField g.household.raw "resident" true
    && boolField adult "resident" true && boolField adult "taxResident" true
    && strField raw "payer" == "company" && boolField raw "payerResident" false
    && !boolField raw "deposit" false && !boolField raw "sovereignBond" false
    && (date == "" || (PeGlobal.Consumption.peDate date && date.startsWith s!"{g.year}-"))

def additionalCompanyInterest (g : CanonGlobal) : List Charge :=
  g.incomes.zipIdx.filterMap fun (i,n) =>
    let raw := ((arrField g.raw "incomes")[n]?).getD Json.null
    if !ordinaryAdditional g i raw then none else
    some (charge .pit "Impuesto a la renta de segunda categoría (additional loan interest)" i.amount
      (fun b => b - divR .down (2000 * b) BP)
      (fun net => divR .halfUp (625 * net) BP)
      (event := s!"income {n + 1}, person {i.person + 1}, received in {g.year}")
      (statute := "SUNAT TUO LIR arts24(a),36 (20% deduction),52-A/72 (6.25% of net, final withholding),57(d) (receipt basis); art19(i) financial-deposit exemption. Current official chapters read26November2026; both2025/2026. Ordinary personal loan from resident company; before withholding settlement."))

def additionalNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then [] else
  if g.incomes.zipIdx.any (fun (i,n) => i.kind == .interest && i.amount != 0 &&
    !ordinaryAdditional g i (((arrField g.raw "incomes")[n]?).getD Json.null)) then
    ["Additional interest outside ordinary resident-company personal-loan scope: payer/residence/instrument/receipt-year/adult/withheld facts need separate treatment. No additional charge computed for those records; financial deposits and other debt classes are not certified by this loan rule."]
  else []

def family : Family :=
  { name := "1100 resident company interest", covers := [.pit], run := fun _ g _ => companyInterest g ++ additionalCompanyInterest g }

def withInterest (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ additionalNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withInterest d.base, years := d.years.map withInterest }

end PeGlobal.Interest
