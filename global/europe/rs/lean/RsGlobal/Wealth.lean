import RsGlobal.Pit
import TaxKernel.Global2.TransferX

/-!
# RS 2025: Wealth family not reached (incomplete)

* 4300 Inheritance and gift tax (Zakon o porezima na imovinu (porez na nasleđe i poklon)): tried not read; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)


## 4300 Porez na nasleđe i poklon
Source: Zakon o porezima na imovinu (Sl. glasnik RS 26/2001 ... 94/2024), consolidated text, paragraf.rs, fetched 2026-11-21.
* čl. 19: second order of succession "po stopi od 1,5%"; third and further order or not related "po stopi od 2,5%"
* čl. 21: not paid by "1) naslednik prvog naslednog reda, supružnik i roditelj ostavioca, odnosno poklonoprimac prvog naslednog reda i supružnik poklonodavca"; 5)-5a) foundations and endowments for public-benefit purposes
-/

namespace RsGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Zakon o porezima na imovinu čl. 19 (second order of succession 1,5 %; third and further, unrelated 2,5 %), čl. 21 tač. 1) and 5)-5a) (first order, spouse, parent and public-benefit foundations exempt) -/
def p6naslClass : Relation → Nat
  | .sibling => 0
  | .nieceNephew => 0
  | .otherRelative => 1
  | .unrelated => 1
  | _ => 1
def p6nasl : InheritanceTax :=
  { name := "Porez na nasleđe i poklon", classOf := p6naslClass,   classes := [{ allowance := 0, sched := Schedule.flat 150 },   { allowance := 0, sched := Schedule.flat 250 }],   exemptRelations := [.spouse, .child, .grandchild, .parent, .charity], lookbackYears := 0 }

/-- OfficialFinancepublished PropertyTaxAct consolidation94/2024, effective2025-01-01.
https://www.mfin.gov.rs/upload/media/bxqPJF_675ab24783517.docx
Arts14(6)-(7),15-19,21(1)-(3): companyshares excluded; monetary100000RSD deduction;
explicit successionorder; qualified farmer/sharedhousehold and single-flat initial exemptions.
Later occupation-change reporting and recovery remain outside this initial assessment. -/
def acquisitionOrder25 (g : CanonGlobal) : Int :=
  (g.raw.getObjValAs? Int "statutorySuccessionOrder").toOption.getD 0

/-- The raw company-interest label is paired with an explicit legal-description fact.
The shared AssetKind parser has listedShares/unlistedShares, so it is not changed here. -/
def acquisitionShares25 (g : CanonGlobal) : Bool :=
  (arrField g.raw "transfers").toList.all (fun j => strField j "assetKind" == "shares") &&
  boolField ((g.raw.getObjVal? "facts").toOption.getD Lean.Json.null) "sharesRepresentCompanyInterestOrSecurity"

def acquisitionScope25 (g : CanonGlobal) : Bool :=
  let order := acquisitionOrder25 g
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && boolField g.raw "resident" &&
  boolField g.raw "singleTransferFromSamePersonInCalendarYear" && boolField g.raw "netAcquisitionEqualsDeclaredValue" &&
  (order == 1 || order == 2 || order == 3) &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty &&
    (tx.2.assetKind == some .deposits || tx.2.assetKind == some .home ||
     tx.2.assetKind == some .land || tx.2.assetKind == some .listedShares ||
     tx.2.assetKind == some .unlistedShares || acquisitionShares25 g))

def acquisitionCharges25 (g : CanonGlobal) : List Charge :=
  let order := acquisitionOrder25 g
  (transfersX g).map fun (t, x) =>
    let value := pos t.statutoryValue
    let householdRelief := order == 2 && boolField g.raw "sharedHouseholdAtLeastOneYear" &&
      ((x.assetKind == some .home && boolField g.raw "singleFlatAcquisition") ||
       (x.assetKind == some .land && boolField g.raw "qualifyingFarmerAtAcquisition" &&
        boolField g.raw "propertyUsedInAgriculturalActivity"))
    let exempt := order == 1 || (t.kind == .inheritance && t.relation == .parent) ||
      x.assetKind == some .listedShares || x.assetKind == some .unlistedShares || acquisitionShares25 g || householdRelief
    let allowance := if x.assetKind == some .deposits then 100000 else 0
    let due := if exempt then 0 else pos (value - allowance) * (if order == 2 then 15 else 25) / 1000
    let event := if t.kind == .gift then "gift 1" else "inheritance 1"
    charge .estate "Porez na nasleđe i poklon" value id (fun _ => due)
      (event := event)
      (statute := "PropertyTaxActArts14(6)-(7),15-19,21(1)-(3),94/2024effective2025-2026(unchanged):100000RSDmonetarydeduction,sharesexcluded,explicitorder1.5%/2.5%,parentinheritance/qualifiedfarm/one-flat exemptions")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Porez na nasleđe i poklon", covers := [.estate],
     run := fun args g prev =>
       if acquisitionScope25 g then acquisitionCharges25 g else p6nasl.charges g.transfers "Zakon o porezima na imovinu čl. 19 (second order of succession 1,5 %; third and further, unrelated 2,5 %), čl. 21 tač. 1) and 5)-5a) (first order, spouse, parent and public-benefit foundations exempt)" }]

def absent : List Absent :=
  []

def notes : List String := ["RS 4300 Porez na nasleđe i poklon: consolidated to Sl. glasnik RS 94/2024 (paragraf.rs)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []
  ++ (if !g.transfers.isEmpty && !acquisitionScope25 g then ["4300 čl. 21 tač. 2)-3) (second-order heir: farm assets or one flat after a year in the same household) and the other exemptions not applied; the base is market value less debts (čl. 14: the input value stands in); a parent's gift is taxed at 1,5 % (only the deceased's parent is exempt), taken as exempt here"] else [])

#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .sibling } == 1500
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 15000
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 2500
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 25000

end RsGlobal.Wealth
