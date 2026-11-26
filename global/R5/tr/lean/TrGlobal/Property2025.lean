import TaxKernel.Global2

/- Emlak Vergisi Kanunu 1319 articles7/8,17/18 and29(4), actual held
official Mevzuat PDF read; 2025 tax year and supplied assessment facts.
https://www.mevzuat.gov.tr/mevzuatmetin/1.4.1319.pdf
Residential buildings and arazi: 1 per mille; other buildings: 2;
arsa: 3. Metropolitan municipal areas double these rates.
Article29 ignores fractions below TRY1000 in the assessed value and
below TRY1 in the tax. Only one full-year/full-interest household object
with confirmed classification, value, no other exemptions/reductions,
no article16 land relief and no new-building minimum is represented.
Valuation, eligibility, municipality and later amendments need review.
Building values are below the 2025 valuable-dwelling threshold; that
existing separate computation and all other families are preserved.
-/
namespace TrGlobal.Property2025
open Lean TaxKernel TaxKernel.Global

def propertyClass (g : CanonGlobal) : String := strField g.raw "trPropertyClassConfirmed"

def enabled (g : CanonGlobal) : Bool :=
  let d := strField g.raw "date"
  let v := intField g.raw "trPropertyValueBeforeRoundingConfirmed" (-1)
  let cl := propertyClass g
  let kind := if cl == "residential" then AssetKind.home else if cl == "other_building" then .realEstate else .land
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide ("2025-01-01" <= d && d <= "2025-12-31") &&
    0 <= v && v < 15709000 &&
    (cl == "residential" || cl == "other_building" || cl == "arazi" || cl == "arsa") &&
    g.assets.all (fun a => a.kind == kind && a.assessed == v && a.person == 0) &&
    (g.raw.getObjValAs? Bool "metropolitan").isOk &&
    boolField g.raw "trOtherTaxCompleteFacts" && boolField g.raw "trOtherTaxRules2025Confirmed" &&
    boolField g.raw "trPropertyNoOtherReliefsConfirmed" &&
    boolField g.raw "trPropertyFullYearFullInterestConfirmed" &&
    boolField g.raw "trPropertyNoNewBuildingMinimumConfirmed" &&
    boolField g.raw "trLandNoArticle16ReliefConfirmed"

def base (g : CanonGlobal) : Int :=
  (pos (intField g.raw "trPropertyValueBeforeRoundingConfirmed") / 1000) * 1000

def amount (g : CanonGlobal) : Int :=
  let cl := propertyClass g
  let bp := if cl == "arsa" then 30 else if cl == "other_building" then 20 else 10
  divR .down (base g * bp * (if boolField g.raw "metropolitan" then 2 else 1)) BP

def statute : String := "EVK1319articles7/8,17/18,29(4); confirmed2025classification/metropolitan/wholeinterest/nootherreliefs;1000TRYassessment/1TRYtaxfractionsignored; https://www.mevzuat.gov.tr/mevzuatmetin/1.4.1319.pdf"

def family (f : Family) : Family :=
  { f with run := fun args g prev =>
      let cs := f.run args g prev
      if propertyClass g == "arazi" || propertyClass g == "arsa" then
        cs ++ [charge .propertyRecurrent "Emlak vergisi (arazi/arsa)"
          (intField g.raw "trPropertyValueBeforeRoundingConfirmed") (fun _ => base g)
          (fun _ => amount g) (level := .local) (event := "asset 1") (statute := statute)]
      else cs.map fun c => if c.oecd == .propertyRecurrent then
        { c with base := base g, relieved := base g, gross := amount g, credit := 0, due := amount g, statute := statute }
        else c }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let selected : GlobalModel := { dm.base with families := dm.base.families.map fun f =>
          if f.name == "4400 tapu harcı, 4100 emlak vergisi" then family f else f }
      { dm with base := { selected with unsupported := fun args g =>
          (selected.unsupported args g).filter fun s => s != "emlak vergisi on land (arsa binde 3, arazi binde 1: art. 18) not read; not computed" } }
    else dm
end TrGlobal.Property2025
