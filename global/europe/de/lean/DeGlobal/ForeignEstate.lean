import DeGlobal.AssessedEstate
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace DeGlobal.ForeignEstate
open TaxKernel TaxKernel.Global Lean

/- ErbStG21(1)-(3), BMF ErbStH2020 R/H E21, current official text read:
https://www.gesetze-im-internet.de/erbstg_1974/__21.html
An explicitly separately assessed acquisition/class and statutory foreign/total
asset allocation are inputs. Valuation, exemptions, debt allocation, prior gifts,
foreign-currency translation and treaty computations are not inferred here.
Only one foreign state, claimed final paid nonrefundable tax within five years,
and stated qualifying foreign assets. Final whole-EUR presentation floors the
rational amount after credit; no statutory fractional rounding rule asserted. -/
def enabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    g.transfers.length == 1 && g.transfers.all (fun t => t.kind == .inheritance && t.prior.isEmpty) &&
    TaxKernel.K.«deAssessmentStage».str g.raw == "foreign21" &&
    TaxKernel.K.«deCredit21CompleteFacts».bool g.raw && TaxKernel.K.«deCredit21Claimed».bool g.raw &&
    TaxKernel.K.«deCredit21WithinFiveYears».bool g.raw &&
    TaxKernel.K.«deCredit21FinalPaidNonRefundable».bool g.raw &&
    TaxKernel.K.«deCredit21NoTreatyOverride».bool g.raw &&
    TaxKernel.K.«deCredit21SingleForeignState».str g.raw != "" &&
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD 0 Json.null
    0 <= TaxKernel.K.«deAssessedTaxableAcquisition».int raw (-1) &&
      [1,2,3].contains (TaxKernel.K.«deTariffClass».int raw 0) &&
      0 <= TaxKernel.K.«deCredit21ForeignTaxPaid».int raw (-1) &&
      0 <= TaxKernel.K.«deCredit21ForeignTaxableAssets».int raw (-1) &&
      0 < TaxKernel.K.«deCredit21TotalTaxableAssets».int raw 0 &&
      TaxKernel.K.«deCredit21ForeignTaxableAssets».int raw 0 <= TaxKernel.K.«deCredit21TotalTaxableAssets».int raw 0

def due (raw : Json) : Int :=
  let tax := AssessedEstate.tax (TaxKernel.K.«deTariffClass».int raw 3)
    (TaxKernel.K.«deAssessedTaxableAcquisition».int raw 0)
  let total := TaxKernel.K.«deCredit21TotalTaxableAssets».int raw 1
  let foreign := TaxKernel.K.«deCredit21ForeignTaxableAssets».int raw 0
  let paid := TaxKernel.K.«deCredit21ForeignTaxPaid».int raw 0
  let credit := min (paid * total) (tax * foreign)
  divR .down (pos (tax * total - credit)) total

def charges (g : CanonGlobal) : List Charge :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).getD 0 Json.null
  let value := TaxKernel.K.«deAssessedTaxableAcquisition».int raw 0
  [charge .estate "Erbschaftsteuer" value (fun v => toMultiple .down 100 (pos v))
    (fun _ => due raw) (event := "inheritance 1")
    (statute := "ErbStG10(1),19(1),(3),21(1)-(3): separately assessed taxable acquisition/class; qualifying single-state foreign-tax credit; whole-EUR final presentation")]

end DeGlobal.ForeignEstate
