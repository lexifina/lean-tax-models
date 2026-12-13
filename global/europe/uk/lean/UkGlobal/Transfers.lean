import UkGlobal.Pit
import TaxKernel.Global2.Valuation
import TaxKernel.Keys
import TaxKernel.KeyRead
import UkGlobal.FamilyIds

/-!
# United Kingdom 2025: inheritance tax on the estate (4300)

Sources: IHTA 1984 s. 7, s. 18 and Sch. 1 at 2025-07-01 (legislation.gov.uk, `uk/law/ihta_*_2025-07-01.html`).
* **Sch. 1** Table of Rates of Tax: "0 | 325,000 | Nil"; "325,000 | ... | 40" per cent.
* **s. 18 (1)**: "A transfer of value is an exempt transfer to the extent that the value transferred is attributable to
  property which becomes comprised in the estate of the transferor's spouse or civil partner".
IHTA 1984 s. 160: "the value at any time of any property shall ... be the price which the property might reasonably be
  expected to fetch if sold in the open market at that time": the estate is valued at market value (`value`; an
  `assessed` key is not the IHT value; kernel 2.19.0 `estateChargeBy .market`).
The entity's inheritances are read as the legacies of one estate (estate-based tax, `estateCharge`); lifetime gifts
are potentially exempt transfers (s. 3A) and are not charged here. A transfer row marked `trustTenYearCharge`
represents a relevant-property trust's ten-year anniversary. Its `value` is current relevant property;
`trustRateRelatedValue` is the historic related-property/same-day amount included only in the rate calculation, and
`trustNilRateBandUsed` is the cumulative amount which reduces the available nil-rate band.
-/

namespace UkGlobal.Transfers
open TaxKernel TaxKernel.Global

def ihtCharge (ts : List Transfer) : Charge :=
  estateChargeBy .market "Inheritance tax" (Schedule.flat 4000) {} 325000 [.spouse, .charity] (ts.filter (·.kind == .inheritance))
    "IHTA 1984 s. 7, Sch. 1 (nil-rate band £325,000, 40 %), s. 18 (spouse)"

/-- IHTA 1984 s38(3), s7, s18 and Sch1; one ordinary2025cash estate.
https://www.legislation.gov.uk/ukpga/1984/51/section/38/2025-10-01
HMRC IHTM26131/26141/26142: all chargeable specific gifts free of tax,
residue wholly exempt, no lifetime cumulation or other estate titles. -/
def simpleGrossingDue25 (pecuniary : Int) : Int :=
  divR .down (pos (pecuniary - 325000) * 4000) 6000

def simpleGrossingScope25 (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? TaxKernel.K.«facts».name).toOption.getD Lean.Json.null
  let pec := TaxKernel.K.«freeOfTaxPecuniaryLegacies».int g.raw
  let debts := TaxKernel.K.«documentedEstateDebts».int g.raw
  g.year == 2025 && g.transfers.length == 1 && TaxKernel.K.«oneDecedentWholeEstate».bool g.raw &&
  TaxKernel.K.«deathDate».str g.raw == "2025-10-01" && pec > 0 && debts >= 0 &&
  TaxKernel.K.«estateGrossValue».int g.raw - debts >= pec + simpleGrossingDue25 pec &&
  TaxKernel.K.«nonFreeOfTaxPecuniaryLegacies».int g.raw == 0 &&
  TaxKernel.K.«exemptResiduePercent».int g.raw == 100 && TaxKernel.K.«qualifyingCharityLegacy».int g.raw == 0 &&
  TaxKernel.K.«unusedBasicNilRateBandTransferPercent».int g.raw == 0 &&
  TaxKernel.K.«decedentAndSpouseLongTermUKResidentAllAssetsDomestic».bool f &&
  TaxKernel.K.«oneWholeFreeGeneralCashEstateNoJointOrSettledComponents».bool f &&
  TaxKernel.K.«allPecuniaryLegaciesToChargeableAdultChildrenFreeOfTax».bool f &&
  TaxKernel.K.«allResidueToQualifyingExemptSpouseUnderSection18».bool f &&
  TaxKernel.K.«noResidenceNilRateBandOrEarlierSevenYearTransferClaim».bool f &&
  TaxKernel.K.«noCharityReducedRateQuickSuccessionBenhamGrossingOrAbatement».bool f &&
  TaxKernel.K.«noBusinessAgriculturalWoodlandHeritageOrDutyDeathRelief».bool f &&
  TaxKernel.K.«sourceValuesAreCompleteStatutoryMarketValuations».bool f &&
  TaxKernel.K.«noForeignTaxOtherClaimsOrTrusts».bool f &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .child &&
    t.prior.isEmpty && t.value == TaxKernel.K.«estateGrossValue».int g.raw)

def simpleGrossingCharge25 (g : CanonGlobal) : Charge :=
  let pec := TaxKernel.K.«freeOfTaxPecuniaryLegacies».int g.raw
  let due := simpleGrossingDue25 pec
  charge .estate "Inheritance tax" (pec + due) id (fun _ => due) (event := "estate")
    (statute := "IHTA1984s38(3),s7,s18,Sch1; one2025cashestate, allchargeablepecuniarylegaciesfreeoftax, residue whollyqualifyingspouseexempt, no lifetimecumulation orotherclaims; wholeGBP charge")

def charges (g : CanonGlobal) : List Charge :=
  if simpleGrossingScope25 g then [simpleGrossingCharge25 g] else
  if g.transfers.any (·.kind == .inheritance) then [ihtCharge g.transfers] else []

/-- IHTA 1984 s. 66 and HMRC IHTM42085-42087. The notional lifetime transfer is current relevant property plus
rate-related historic value. The notional 20% lifetime tax is converted to the ten-year rate by multiplying by
3/10, capped inherently at 6%. Only current relevant property is subjected to that rate. -/
def trustTenYearDue (value rateRelated nilRateBandUsed : Int) : Int :=
  let relevant := pos value
  let notional := relevant + pos rateRelated
  if notional == 0 then 0 else
    let available := pos (325000 - pos nilRateBandUsed)
    let taxable := pos (notional - available)
    divR .down (relevant * taxable * 600) (notional * BP)

def trustCharges (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.filter fun (_, i) =>
    boolField ((TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null) "trustTenYearCharge").map fun (t, i) =>
      let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
      let related := pos (TaxKernel.K.«trustRateRelatedValue».int raw)
      let used := pos (TaxKernel.K.«trustNilRateBandUsed».int raw)
      charge .estate "Inheritance tax: relevant-property trust ten-year charge" t.value id
        (fun _ => trustTenYearDue t.value related used) (event := s!"trust anniversary {i + 1}")
        (statute := "IHTA 1984 ss. 62A-62C, 66, 68; HMRC IHTM42085-42087 (current relevant property; related property and same-day additions in the notional transfer; available nil-rate band; actual rate 3/10 of the notional lifetime rate, maximum 6%)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 inheritance tax", id := some UkGlobal.FamilyIds.fam4300InheritanceTax, covers := [.estate],
     run := fun args g prev =>
       charges g ++ trustCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["UK 4300: IHTA 1984, estate of the entity's legacies"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !simpleGrossingScope25 g && g.transfers.any (·.kind == .inheritance) then
     [if ((TaxKernel.K.«transfers».arr g.raw).toList.any (fun j => TaxKernel.K.«qualifyingHomeValue».int j > 0))
       then "transferable residence allowance (s. 8A), 36 % charity rate and other property reliefs (BPR, APR) not modelled; charities taken as exempt (s. 23, not read)"
       else "residence nil-rate band (s. 8D), transferable nil-rate band (s. 8A), 36 % charity rate, reliefs (BPR, APR) and taper not modelled; charities taken as exempt (s. 23, not read)"] else [])
  ++ (if g.transfers.any (·.kind == .gift) then ["lifetime gifts: potentially exempt transfers (s. 3A) not charged; chargeable lifetime transfers not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ihtCharge [{ kind := .inheritance, value := 500000, relation := .child }]).due == 70000
#guard (ihtCharge [{ kind := .inheritance, value := 325000, relation := .child }]).due == 0
#guard (ihtCharge [{ kind := .inheritance, value := 900000, relation := .spouse }]).due == 0
#guard trustTenYearDue 450000 0 50000 == 10500
#guard trustTenYearDue 350000 150000 50020 == 9450
#guard trustTenYearDue 300000 0 0 == 0

end UkGlobal.Transfers
