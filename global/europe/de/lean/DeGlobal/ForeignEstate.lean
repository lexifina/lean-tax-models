import DeGlobal.AssessedEstate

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
    strField g.raw "deAssessmentStage" == "foreign21" &&
    boolField g.raw "deCredit21CompleteFacts" && boolField g.raw "deCredit21Claimed" &&
    boolField g.raw "deCredit21WithinFiveYears" &&
    boolField g.raw "deCredit21FinalPaidNonRefundable" &&
    boolField g.raw "deCredit21NoTreatyOverride" &&
    strField g.raw "deCredit21SingleForeignState" != "" &&
    let raw := (arrField g.raw "transfers").getD 0 Json.null
    0 <= intField raw "deAssessedTaxableAcquisition" (-1) &&
      [1,2,3].contains (intField raw "deTariffClass" 0) &&
      0 <= intField raw "deCredit21ForeignTaxPaid" (-1) &&
      0 <= intField raw "deCredit21ForeignTaxableAssets" (-1) &&
      0 < intField raw "deCredit21TotalTaxableAssets" 0 &&
      intField raw "deCredit21ForeignTaxableAssets" 0 <= intField raw "deCredit21TotalTaxableAssets" 0

def due (raw : Json) : Int :=
  let tax := AssessedEstate.tax (intField raw "deTariffClass" 3)
    (intField raw "deAssessedTaxableAcquisition" 0)
  let total := intField raw "deCredit21TotalTaxableAssets" 1
  let foreign := intField raw "deCredit21ForeignTaxableAssets" 0
  let paid := intField raw "deCredit21ForeignTaxPaid" 0
  let credit := min (paid * total) (tax * foreign)
  divR .down (pos (tax * total - credit)) total

def charges (g : CanonGlobal) : List Charge :=
  let raw := (arrField g.raw "transfers").getD 0 Json.null
  let value := intField raw "deAssessedTaxableAcquisition" 0
  [charge .estate "Erbschaftsteuer" value (fun v => toMultiple .down 100 (pos v))
    (fun _ => due raw) (event := "inheritance 1")
    (statute := "ErbStG10(1),19(1),(3),21(1)-(3): separately assessed taxable acquisition/class; qualifying single-state foreign-tax credit; whole-EUR final presentation")]

end DeGlobal.ForeignEstate
