import PeGlobal.Y2026.Model
import PeGlobal.Shared.LegalFacts

/-!
Peru, provincial municipal vehicle tax, 2025 and 2026. Official TUO LTM,
D.S.156-2004-EF, compilation4July2026, articles30,31,35:
https://diariooficial.elperuano.pe/Normas/obtenerDocumento?idNorma=29
"de periodicidad anual"; "al 1 de enero del año a que corresponda la
obligación tributaria"; "el adquirente asumirá la condición de contribuyente
a partir del 1 de enero del año siguiente de producido el hecho".
The four quarterly payments are installments of "el impuesto total resultante".

Existing dates state ownership; months alone cannot determine the January1
owner of a partial-year record. The ordinary full-year snapshot convention
is retained. This corrects annual timing of the existing original-value
component. The statutory annual MEF reference floor, remaining heavy classes,
loss relief and settlement precision remain uncomputed. Truck/bus class definitions
are additionally read in the official2025/2026annex continuations; massKg
means gross vehicle weight for these PE classes. Original Spanish
clauses, source versions/hashes, annual UIT and conditions for both years:
owners/PE/annual_vehicle/LAW.json and owners/PE/heavy_vehicle/LAW.json.
No specific province is inferred.
-/

namespace PeGlobal.AnnualVehicle
open TaxKernel TaxKernel.Global

def readYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def annualSpec (g : CanonGlobal) : VehicleTax :=
  let t := if g.year == 2026 then PeGlobal.Y2026.Property.vehicular26
    else PeGlobal.Property.vehicular
  { t with proRata := false, kinds := t.kinds ++ [.truck, .bus] }

/-- Existing holding dates state the January1 position. Partial snapshots
without that information remain unresolved. -/
def ownerAtStart (g : CanonGlobal) (v : Vehicle) : Option Bool :=
  -- L057 D5: the held dates are typed (`DateIn`); the days compare by `CalDay.ord` (as the ISO texts did)
  let jan : Nat := g.year * 10000 + 101
  let dec : Nat := g.year * 10000 + 1231
  let given (x : DateIn) : Bool := x != .absent
  let lt (a b : Option Nat) : Bool := match a, b with | some x, some y => decide (x < y) | _, _ => false
  let fo := v.heldFrom.ord?
  let to := v.heldTo.ord?
  if (given v.heldFrom && fo.isNone) || (given v.heldTo && to.isNone) then none
  else if given v.heldFrom && given v.heldTo && lt to fo then none
  else if (given v.heldFrom && lt (some jan) fo) ||
      (given v.heldTo && lt to (some jan)) then some false
  else if given v.heldFrom || to == some jan then some true
  else if v.months == 12 && (!given v.heldTo || !lt to (some dec)) then some true
  else none

def heavy (v : Vehicle) : Bool := v.kind == .truck || v.kind == .bus

/-- Existing massKg is the mass specified by this country's statute: GVW here.
2025/2026 official annexes: camion "igual o mayor a 4 000 Kg";
bus/omnibus "que exceda a 4 000 Kg". -/
def massAllowed (v : Vehicle) : Bool :=
  if v.kind == .truck then decide (4000 <= v.massKg)
  else if v.kind == .bus then decide (4000 < v.massKg)
  else true

def massNotes (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, k) =>
    if !heavy v || massAllowed v then none else
    if v.massKg < 0 then
      some s!"Impuesto al Patrimonio Vehicular: vehicle {k + 1} ({v.source}, {v.kind}): statutory gross vehicle weight massKg missing; heavy original-value component uncomputed. Official annual annex definitions: truck at least4000kg, bus above4000kg."
    else some s!"Impuesto al Patrimonio Vehicular: vehicle {k + 1} ({v.source}, {v.kind}): supplied gross vehicle weight is outside this heavy statutory definition; classification unresolved, no passenger-vehicle tariff inferred. Official annual annex definitions: truck at least4000kg, bus above4000kg."

def classSpec (g : CanonGlobal) (v : Vehicle) : VehicleTax :=
  let t := annualSpec g
  if !heavy v then t else
  let rm := if g.year == 2026 then "008-2026-EF/15" else "010-2025-EF/15"
  { t with statute := t.statute ++ s!"; RM{rm}, annex DEFINICIONES: CAMIÓN peso bruto vehicular igual o mayor a 4 000 Kg; BUS/ÓMNIBUS peso bruto vehicular que exceda a 4 000 Kg. massKg denotes statutory gross vehicle weight." }

def charges (g : CanonGlobal) : List Charge :=
  let t := annualSpec g
  g.vehicles.zipIdx.filterMap fun (v, k) =>
    if t.computesIn g v && massAllowed v && ownerAtStart g v == some true then
      some ((classSpec g v).toChargeIn g v k)
    else none

def timingNotes (g : CanonGlobal) : List String :=
  let t := annualSpec g
  g.vehicles.zipIdx.filterMap fun (v, k) =>
    if !t.computesIn g v || !massAllowed v then none else
    match ownerAtStart g v with
    | some true => none
    | some false => some s!"Impuesto al Patrimonio Vehicular: vehicle {k + 1} ({v.source}): this record does not state ownership on January1 of {g.year}. LTM31 assigns the transferee liability from the following January1; no current-year vehicle charge for this party."
    | none => some s!"Impuesto al Patrimonio Vehicular: vehicle {k + 1} ({v.source}): January1 ownership unresolved from the partial or invalid holding interval. Annual original-value component uncomputed; this is not an exemption (LTM30,31,35)."

def scopeNote (g : CanonGlobal) : String :=
  let cohort := if g.year == 2026 then "2023-2025" else "2022-2024"
  let minimum := if g.year == 2026 then "82.50 booked as82" else "80.25 booked as80"
  s!"Impuesto al Patrimonio Vehicular: annual original-acquisition-value component, January1 owner (LTM30,31,35); first-registration years {cohort}. Annual MEF reference-table floor not applied, so complete liability remains uncomputed; other heavy classes, including remolcadores, and LTM33 loss relief not computed. Truck/bus massKg denotes statutory gross vehicle weight; missing or out-of-class GVW is uncomputed. Annual minimum {minimum}; settlement precision unresolved. Provincial municipality of the actual owner's domicile; no province assumed."

def withAnnual (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id == some PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular then
        { f with run := fun args g prior =>
          if readYear g then charges g else f.run args g prior }
      else f,
    unsupported := fun args g =>
      let notes := m.unsupported args g
      if !readYear g || g.vehicles.isEmpty then notes else
      let legacy := PeGlobal.Property.unsupported args g
      (notes.filter fun s => !legacy.contains s) ++ [scopeNote g] ++
        vehicleTaxUnknown "Impuesto al Patrimonio Vehicular" [annualSpec g] g ++
        vehicleTaxUnmatched "Impuesto al Patrimonio Vehicular" [annualSpec g] g ++
        massNotes g ++ timingNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withAnnual d.base, years := d.years.map withAnnual }

end PeGlobal.AnnualVehicle
