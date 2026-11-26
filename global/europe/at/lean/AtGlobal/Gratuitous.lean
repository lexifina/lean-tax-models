import TaxKernel.Global2

/- GrEStG 1987, RIS version 2025-07-01, sections 4(1), 6(1)Z2 and
7(1)Z2(a): a gratuitous non-agricultural property acquisition uses the
Grundstueckswert and the 0.5/2/3.5% tariff at EUR250000/EUR400000.
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004531&FassungVom=2025-07-01
Actual official text read. One full-interest household acquisition
with zero consideration and confirmed property value is represented
through the existing property-transfer input. No relevant five-year
prior acquisitions, other exemptions, agricultural/forestry property
or foundation are supplied as confirmed facts. Property valuation,
eligibility and later amendment history require separate review.
This branch covers 2025 inputs from 1 July with the applicable law
confirmed. Whole-EUR presentation retains the existing floor.
-/
namespace AtGlobal.Gratuitous
open Lean TaxKernel TaxKernel.Global

def enabled (g : CanonGlobal) : Bool :=
  let d := strField g.raw "date"
  let v := intField g.raw "atTransferPropertyValueConfirmed" (-1)
  g.year == 2025 && g.entity == .household && g.purchases.length == 1 &&
    g.assets.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide ("2025-07-01" <= d && d <= "2025-12-31") &&
    1100 < v && g.purchases.all (fun p => p.kind.isRealEstate && p.price == 0 &&
      p.assessed == v && !p.firstHome) &&
    strField g.raw "atTransferClass" == "gratuitous_property" &&
    boolField g.raw "atOtherTaxCompleteFacts" &&
    boolField g.raw "atOtherTaxRules2025Confirmed" &&
    boolField g.raw "atTransferNoOtherExemptionsConfirmed" &&
    boolField g.raw "atTransferNotAgriculturalOrForestryConfirmed" &&
    boolField g.raw "atTransferNotFoundationConfirmed" &&
    boolField g.raw "atTransferNoPriorFiveYearAcquisitionsConfirmed" &&
    boolField g.raw "atTransferSingleFullInterestConfirmed"

def amount (v : Int) : Int :=
  divR .down (min v 250000 * 50 + min (pos (v - 250000)) 150000 * 200 +
    pos (v - 400000) * 350) BP

def family (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .transactions then
        let v := intField g.raw "atTransferPropertyValueConfirmed"
        let due := amount v
        { c with base := v, relieved := v, gross := due, credit := 0, due := due, statute := "GrEStG1987sections4(1),6(1)Z2,7(1)Z2a; confirmed2025gratuitousproperty/no5yearprioracquisitions;0.5/2/3.5pct; https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004531&FassungVom=2025-07-01" }
      else c }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let selected : GlobalModel := { dm.base with families := dm.base.families.map fun f =>
          if f.name == "4400 transfer duties" then family f else f }
      { dm with base := { selected with unsupported := fun args g =>
          (selected.unsupported args g).map fun s => s.replace "family and gratuitous transfers (§ 7 (1) Z 2) are not purchases" "other family and gratuitous transfers (§ 7 (1) Z 2) require additional facts" } }
    else dm
end AtGlobal.Gratuitous
