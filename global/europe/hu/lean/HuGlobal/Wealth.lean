import HuGlobal.Pit
import TaxKernel.Global2.TransferX

/-!
# HU 2025: Wealth family not reached (incomplete)

* 4300 Inheritance and gift tax (Itv. 8-17. § (öröklési illeték, 18 %; close relatives exempt)): tried not read; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited)**: PwC Worldwide Tax Summaries, HU, Individual - Other taxes, accessed  (live page): net wealth tax: none (PwC WWTS Individual - Other taxes,  (live page))


## 4300 Öröklési illeték
Source: 1990. évi XCIII. törvény az illetékekről (Itv.), net.jogtar.hu `docid=99000093.tv`.
* 12. § (1): "Az öröklési és az ajándékozási illeték általános mértéke ... az egy-egy örökösnek, hagyományosnak juttatott örökség és a megajándékozottnak juttatott ajándék tiszta értéke után 18%." (2): lakástulajdon "9%"
* 16. § (1) i): "az örökhagyó egyenes ági rokona ..., valamint túlélő házastársa által megszerzett örökrész"; j): "az örökhagyó testvére által megszerzett örökrész"; d): movables up to 300 000 Ft per heir
-/

namespace HuGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Itv. 12. § (1) (18 %); 16. § (1) i)-j) (lineal relatives, surviving spouse, siblings exempt) -/
def p6oroklClass : Relation → Nat
  | _ => 0
def p6orokl : InheritanceTax :=
  { name := "Öröklési illeték", classOf := p6oroklClass,   classes := [{ allowance := 0, sched := Schedule.flat 1800 }],   exemptRelations := [.spouse, .child, .grandchild, .parent, .sibling], lookbackYears := 0,   exemptValue := fun t => if t.kind == .gift then pos t.statutoryValue else 0 }

/-- Itv. 12(2): residential ownership 9%; 16(1)i-j and 17(1)p,w family exemptions.
Official primary https://njt.jog.gov.hu/jogszabaly/1990-93-00-00;
dated NAV2025 booklets20 and38 corroborate the same rates and exemptions. -/
def homeAcquisition : InheritanceTax :=
  { p6orokl with
    classes := [{ allowance := 0, sched := Schedule.flat 900 }]
    exemptValue := fun _ => 0 }

/-- Itv11(1)-(2),12(1),16(1)d,i,j,17(1)p,w,102(1)c; NAV2025booklets20/38.
https://njt.jog.gov.hu/jogszabaly/1990-93-00-00
Ordinary domestic cash: no-instrument gift exclusion through150000HUF;
inheritance has300000HUF per-heir movable exempt portion. -/
def cashAcquisitionScope25 (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? "facts").toOption.getD Lean.Json.null
  g.year == 2025 && g.transfers.length == 1 && boolField g.raw "resident" &&
  boolField g.raw "singleOrdinaryCashAcquisition" &&
  boolField f "residentNaturalPerson" &&
  boolField f "singleFullOwnershipDomesticOrdinaryCashAcquisition" &&
  boolField f "cashIsPaymentInstrumentUnderItv102NotSavingsContractOrSecurity" &&
  boolField f "marketAndNetValueEqualDeclaredValue" &&
  boolField f "documentFactsExplicitlyKnown" &&
  boolField g.raw "giftInstrumentIssued" == boolField f "giftInstrumentIssued" &&
  boolField f "noOtherMovablesOrVehiclesOrPersonalEffects" &&
  boolField f "noEmploymentIncomeOrPITOrSocialContributionLiabilityForAcquisition" &&
  boolField f "noCharitablePublicEntityAgriculturalDebtReleaseOrConditionalRelief" &&
  boolField f "noEarlierGiftsDebtsOtherInheritanceOrForeignTaxClaimed" &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty && tx.2.assetKind == some .other &&
    (tx.1.relation == .unrelated ||
     (tx.1.relation == .sibling && boolField f "siblingRelationshipDocumented")))

def cashAcquisition25 (g : CanonGlobal) : List Charge :=
  (transfersX g).map fun (t, _) =>
    let value := pos t.statutoryValue
    let base := if t.relation == .sibling then 0 else
      if t.kind == .inheritance then pos (value - 300000) else
      if boolField g.raw "giftInstrumentIssued" || value > 150000 then value else 0
    charge .estate "Öröklési illeték" value (fun _ => base)
      (fun b => divR .down (1800 * b) BP)
      (event := if t.kind == .gift then "gift 1" else "inheritance 1")
      (statute := "Itv11(2),12(1),16(1)d,j,17(1)w,102(1)c; NAV2025 ordinarycash:150000giftinstrumentthreshold,300000inheritanceexemptportion,18%")

def acquisitionCharges (g : CanonGlobal) : List Charge :=
  if cashAcquisitionScope25 g then cashAcquisition25 g else
  (transfersX g).flatMap fun (t, x) =>
    if x.assetKind == some .home then
      homeAcquisition.charges [t] "Itv. 12(2), 16(1)i-j, 17(1)p,w; residential ownership9%; NAV2025 booklets20/38; https://njt.jog.gov.hu/jogszabaly/1990-93-00-00"
    else
      p6orokl.charges [t] "Itv. 12(1), 16(1)i-j; other property classifications and gift instrument facts may be incomplete"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Öröklési illeték", covers := [.estate],
     run := fun args g prev =>
       acquisitionCharges g }]

def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax: none" }]

def notes : List String := ["HU 4300 Öröklési illeték: net.jogtar.hu Hatályos Jogszabályok Gyűjteménye (current text, fetched 2026-11-21; provisions unchanged in 2025 not checked against the 2025 időállapot)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !cashAcquisitionScope25 g && (transfersX g).any (fun tx => tx.2.assetKind != some .home) then ["4300 the 300 000 Ft movables exemption (16(1)d) and step-relatives 20 000 000 Ft (16(1)c) remain incomplete"] else [])
  ++ (if !cashAcquisitionScope25 g && (transfersX g).any (fun tx => tx.1.kind == .gift && tx.2.assetKind != some .home) then ["4300 non-residential gift duty and instrument facts (Itv11,17) remain incomplete"] else [])

#guard p6orokl.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6orokl.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6orokl.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6orokl.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6orokl.tax { kind := .inheritance, value := 100000, relation := .sibling } == 0
#guard p6orokl.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 0
#guard p6orokl.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 18000
#guard p6orokl.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 180000
#guard p6orokl.tax { kind := .gift, value := 1000000, relation := .unrelated } == 0

end HuGlobal.Wealth
