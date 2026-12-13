import PeGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import PeGlobal.FamilyIds

/-!
Peru national personal securities income, 2025 and 2026.
The household capitalGains field declares ordinary domestic fiscal gains;
disposals are additional transactions. LIR arts. 2(a), 20, 36 and 52-A,
official SUNAT consolidated chapters read 28 November 2026:
"la diferencia existente entre el ingreso neto total ... y el costo computable";
"el veinte por ciento (20%) del total de la renta bruta";
"seis coma veinticinco por ciento (6,25%) sobre sus rentas netas del capital".
The Ley 31662 first final provision extends the listed-securities exemption
only "hasta el 31.12.2023". LIR art. 19(p) was repealed from 2013.
URLs, version dates, hashes and condition review: owners/PE/aggregate_securities/LAW.json.
The existing annual securities family applies its deduction, loss order and
whole-PEN convention once to each person's aggregate and additional transactions.
-/

namespace PeGlobal.AggregateSecurities
open TaxKernel TaxKernel.Global Lean

def readYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def ordinary (g : CanonGlobal) : Bool :=
  g.entity != .company && readYear g && g.household.capitalGains > 0 &&
  (g.household.adults.length == 1 || g.household.adults.length == 2) &&
  PeGlobal.Capital.acquisitionFlagOk g.raw "resident" true &&
  PeGlobal.Capital.acquisitionFlagOk g.household.raw "resident" true &&
  (TaxKernel.K.«adults».arr g.household.raw).toList.all (fun a =>
    PeGlobal.Capital.acquisitionFlagOk a "resident" true &&
    PeGlobal.Capital.acquisitionFlagOk a "taxResident" true)

/-- The household contract splits an aggregate between two adults; records
with actual seller attribution remain additional disposals. Appending preserves
the raw indices of all existing disposal records and their source assertions. -/
def withAggregate (g : CanonGlobal) : CanonGlobal :=
  if !ordinary g then g else
  let gain := g.household.capitalGains
  let shares := if g.household.adults.length == 2 then [half1 gain, half2 gain] else [gain]
  let ds := shares.zipIdx.map fun (amount,p) =>
    ({ kind := .listedShares, person := p, proceeds := amount, cost := 0 } : Disposal)
  { g with disposals := g.disposals ++ ds }

def scopeNotes (g : CanonGlobal) : List String :=
  if !readYear g || g.entity == .company || g.household.capitalGains == 0 then [] else
  if ordinary g then
    ["capitalGains is declared domestic fiscal securities gain before the statutory gross-income deduction. It is combined with additional securities disposals in each adult's annual second-category assessment. Two-adult aggregate attribution follows the household split convention; use itemized records for actual seller attribution. Complete fiscal basis, historical valuation, source, transaction eligibility and withholding settlement are not certified by an aggregate amount."]
  else
    ["capitalGains assessment unresolved: this domestic personal schedule requires an ordinary positive fiscal gain and a domiciled one- or two-adult household. A negative aggregate does not identify gross gains and eligible losses; nonresident, business and other taxpayer profiles need separate treatment. No exemption or final liability inferred."]

/-- Replace the obsolete legacy warning in global output. The legacy PIT
amount stays its baseline; the annual securities family books the assessment. -/
def pitNote (j : Json) (c : HouseholdLine) : Json :=
  if c.capitalGains == 0 then j else
  j.setObjVal! TaxKernel.K.«unsupported».name (Json.arr ((TaxKernel.K.«unsupported».arr j).map fun s =>
    if (s.getStr?.toOption.getD "").startsWith "capitalGains:" then
      Json.str "capitalGains: assessed by the global annual securities family when the domestic domiciled-person profile is established; other profiles remain unresolved. LIR arts. 2(a), 20, 36, 52-A; no current five-UIT exemption."
    else s))

def withSecurities (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c => pitNote (m.pit args c) c,
    families := m.families.map fun f =>
      if (f.id == some PeGlobal.FamilyIds.fam1100RentasDeSegundaCategoriaGanancias) then
        { f with run := fun args g prior => f.run args (withAggregate g) prior }
      else f,
    unsupported := fun args g => m.unsupported args g ++ scopeNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withSecurities d.base, years := d.years.map withSecurities }

end PeGlobal.AggregateSecurities
