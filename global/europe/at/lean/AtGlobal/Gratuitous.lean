import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import AtGlobal.FamilyIds

/- GrEStG 1987, RIS versions 2025-01-01, 2025-07-01 and 2026-01-01:
sections 4(1), 6(1) Z 2 and 7(1) Z 2(a). Operative words:
"für die ersten 250 000 Euro 0,5%, für die nächsten 150 000 Euro 2%,
darüber hinaus 3,5% des Grundstückswertes." The same tariff and the
"innerhalb der letzten fünf Jahre" prior-acquisition aggregation apply
in both 2025 and 2026; 2026-11-26 RIS text confirms no midyear change.
Official pages and hashes are in owners/AT/REFEREE_NOTES.md.

Conditions and scope:
- Modelled: event year/date, one household transaction, one full real-estate
  interest, no consideration, positive confirmed Grundstückswert.
- Input flags: transaction class, complete facts, applicable year's rule,
  no other exemption, not agricultural/forestry, not a foundation, no
  qualifying acquisitions in the prior five years, and one full interest.
  The confirmed value is used; the statutory valuation formula is not computed.
- Not modelled here: partial consideration (the paid part follows Z 3),
  qualifying first-home relief (excluded by firstHome=false), agricultural
  property, foundations, partial interests, prior-acquisition aggregation
  when there are prior transfers, and other exemption eligibility.
2025 and 2026 are separate dated-model keys. The whole-EUR floor remains
the existing display convention.
-/
namespace AtGlobal.Gratuitous
open Lean TaxKernel TaxKernel.Global

def enabled (lawYear : Nat) (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let v := TaxKernel.K.«atTransferPropertyValueConfirmed».int g.raw (-1)
  let firstDate := if lawYear == 2025 then "2025-01-01" else "2026-01-01"
  let lastDate := if lawYear == 2025 then "2025-12-31" else "2026-12-31"
  let ruleConfirmed := if lawYear == 2025 then
    TaxKernel.K.«atOtherTaxRules2025Confirmed».bool g.raw
    else TaxKernel.K.«atOtherTaxRules2026Confirmed».bool g.raw
  (lawYear == 2025 || lawYear == 2026) &&
    g.entity == .household && g.purchases.length == 1 &&
    g.assets.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide (firstDate <= d && d <= lastDate) &&
    -- GrEStG 1987 § 3 (1) Z 1 lit. a (2025 and 2026):
    -- "der für die Berechnung der Steuer maßgebende Wert 1 100 Euro nicht übersteigt".
    1100 < v && g.purchases.all (fun p => p.kind.isRealEstate && p.price == 0 &&
      p.assessed == v && !p.firstHome) &&
    TaxKernel.K.«atTransferClass».str g.raw == "gratuitous_property" &&
    TaxKernel.K.«atOtherTaxCompleteFacts».bool g.raw && ruleConfirmed &&
    TaxKernel.K.«atTransferNoOtherExemptionsConfirmed».bool g.raw &&
    TaxKernel.K.«atTransferNotAgriculturalOrForestryConfirmed».bool g.raw &&
    TaxKernel.K.«atTransferNotFoundationConfirmed».bool g.raw &&
    TaxKernel.K.«atTransferNoPriorFiveYearAcquisitionsConfirmed».bool g.raw &&
    TaxKernel.K.«atTransferSingleFullInterestConfirmed».bool g.raw

def amount (v : Int) : Int :=
  divR .down (min v 250000 * 50 + min (pos (v - 250000)) 150000 * 200 +
    pos (v - 400000) * 350) BP

def family (lawYear : Nat) (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .transactions then
        let v := TaxKernel.K.«atTransferPropertyValueConfirmed».int g.raw
        let due := amount v
        let lawSource := if lawYear == 2025 then
          "https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004531&FassungVom=2025-01-01"
        else
          "https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004531&FassungVom=2026-01-01"
        let yearText := if lawYear == 2025 then "2025-01-01 through 2025-12-31"
          else "2026-01-01 through 2026-12-31"
        { c with
          base := v,
          relieved := v,
          gross := due,
          credit := 0,
          due := due,
          statute := "GrEStG 1987 §§ 4(1), 6(1) Z 2, 7(1) Z 2(a); " ++ yearText ++
            "; no prior five-year acquisitions confirmed; " ++ lawSource }
      else c }

def updateModel (lawYear : Nat) (m : GlobalModel) : GlobalModel :=
  let selected : GlobalModel := { m with families := m.families.map (fun f =>
    if f.id == some AtGlobal.FamilyIds.fam4400TransferDuties then family lawYear f else f) }
  { selected with unsupported := fun args g =>
      let notes := selected.unsupported args g
      let notes := notes.map (fun s =>
        if lawYear == 2025 then
          s.replace "family and gratuitous transfers (§ 7 (1) Z 2) are not purchases" "other family and gratuitous transfers (§ 7 (1) Z 2) require additional facts"
        else
          s.replace "Grunderwerbsteuer: 2026 not modelled (grade C)" "")
      notes.filter (fun s => s != "") }

def selectParsed (dm : DatedModel) (lawDate : Option String) (g : CanonGlobal) : DatedModel :=
    let w := lineWhen lawDate g
    let year := w.year
    if (year == 2025 || year == 2026) && w.eventYear == year &&
        g.year == year && enabled year g then
      if year == 2025 then
        { dm with base := updateModel year dm.base }
      else
        let updatedYears := dm.years.map (fun m =>
          if (toString m.year) == "2026" then updateModel year m else m)
        { dm with years := updatedYears }
    else dm
def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  ((Json.parse line >>= parseGlobal).toOption.map (selectParsed dm lawDate)).getD dm

end AtGlobal.Gratuitous
