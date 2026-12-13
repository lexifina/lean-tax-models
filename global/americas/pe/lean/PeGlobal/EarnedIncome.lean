import TaxKernel.Global2
import PeGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Peru: additional ordinary earned-income records, 2025 and 2026

SUNAT current TUO LIR, chapters V/VI/VII, read26November2026:
art33(a): "El ejercicio individual, de cualquier profesión, arte, ciencia,
oficio o actividades noincluidas expresamente en la tercera categoría."
art34(a): "El trabajo personal prestado en relación de dependencia".
art45: "el veinte por ciento (20%) ... hasta el límite de 24 Unidades
Impositivas Tributarias"; excludes art33(b) functions.
art46: "un monto fijo equivalente a siete (7) Unidades Impositivas Tributarias".
art53: "Hasta5UIT8% ...20UIT14% ...35UIT17% ...45UIT20% ...30%".
Official URLs https://www.sunat.gob.pe/legislacion/renta/ley/capv.pdf,
capvi.pdf, capvii.pdf; original words and source hashes in
owners/PE/earned_income/LAW.json. Annual SUNAT UIT table:2025 S/5350
(D.S.260-2024-EF),2026 S/5500(D.S.301-2025-EF), read bothyears.

The existing typed wages/selfEmployment contract supplies classified,
additional remuneration/ordinary art33(a) receipts. Director functions,
reimbursements, excluded pensions and generic services are different facts.
The kernel stacks both kinds sequentially on the model's actual annual PIT,
so allowances, bands and the fourth-category expense cap are shared once.
Explicit nonresident/foreign/withholding-credit facts need another route.
Gross resources retain the original additional items; social charges are
unchanged and their missing additional-wage base is identified.
-/

namespace PeGlobal.EarnedIncome
open TaxKernel TaxKernel.Global Lean

def typed (i : Income) : Bool := i.kind == .wages || i.kind == .selfEmployment

def selectedYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def eligibleInput (g : CanonGlobal) (i : Income) (raw : Json) : Bool :=
  let adult := ((TaxKernel.K.«adults».arr g.household.raw)[i.person]?).getD Json.null
  let date := TaxKernel.K.«date».str raw
  g.entity != .company && selectedYear g && typed i && i.amount > 0
    && !i.foreign && i.withheld == 0 && i.person < g.household.adults.length
    && TaxKernel.K.«resident».bool g.raw true && TaxKernel.K.«resident».bool g.household.raw true
    && TaxKernel.K.«resident».bool adult true && TaxKernel.K.«taxResident».bool adult true
    && (date == "" || (Consumption.peDate date && date.startsWith s!"{g.year}-"))

def eligible (g : CanonGlobal) (i : Income) (raw : Json) : Bool :=
  eligibleInput g i raw && g.incomes.zipIdx.all (fun (other,n) =>
    other.person != i.person || other.amount == 0 ||
    (if other.kind == .interest || other.kind == .dividend || other.kind == .rent then
       !other.foreign
     else eligibleInput g other (((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null)))

def selected (g : CanonGlobal) : CanonGlobal :=
  { g with incomes := g.incomes.zipIdx.filterMap fun (i,n) =>
      let raw := ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null
      if eligible g i raw then some i else none }

def rules (year : String) : List StackRule :=
  let st := s!"SUNAT TUO LIR arts33(a),34(a),45,46,53: ordinary classified additional earned income, {year}; art45 20% capped24UIT, combined7UIT deduction, progressive8/14/17/20/30% at5/20/35/45UIT; annualUIT2025 S/5350(D.S.260-2024-EF),2026 S/5500(D.S.301-2025-EF). Current official chapters and annual table read26November2026."
  [{ name := "Impuesto a la renta: additional wages", statute := st,
     incomeKinds := [.wages], foreign := some false, into := .wages,
     event := "additional employment remuneration in the assessment year" },
   { name := "Impuesto a la renta: additional ordinary self-employment", statute := st,
     incomeKinds := [.selfEmployment], foreign := some false, into := .selfEmployment,
     event := "additional ordinary independent receipts in the assessment year" }]

def family (m : GlobalModel) : Family :=
  { name := "1100 additional ordinary earned income", covers := [],
    run := fun args g _ => stackCharges m.pit m.route (rules (toString m.year)) args (selected g) }

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || !selectedYear g then [] else
  let gs := selected g
  (if g.incomes.zipIdx.any (fun (i,n) => typed i && i.amount != 0 &&
      !eligible g i (((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null)) then
    ["Additional earned-income record not computed: requires a positive domestic amount, an existing adult, resident profile, zero withholding-credit amount and an item date within the assessment year if supplied. Nonresident, foreign, negative, unplaced, withholding-credit or unclassified income in that person's annual profile needs separate rules."] else []) ++
  (if gs.incomes.any (fun i => i.kind == .wages) then
    ["Additional wages receive annual income-tax treatment; employee/employer social contribution bases, affiliation, gratification exclusions and monthly minimums for these income records are not computed."] else [])

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families ++ [family m],
    unsupported := fun args g =>
      let complete := g.entity != .company && selectedYear g &&
        !(selected g).incomes.isEmpty &&
        g.incomes.zipIdx.all (fun (i,n) => i.kind == .interest || i.kind == .dividend ||
          i.kind == .rent || i.amount == 0 ||
          eligible g i (((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Json.null))
      let prior := m.unsupported args g
      (if complete then prior.filter (fun s =>
        s != "additional income items other than interest, dividends and rent: not taxed by this family")
       else prior) ++ notes g ++
      stackUnknown m.pit m.route (rules (toString m.year)) args (selected g) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end PeGlobal.EarnedIncome
