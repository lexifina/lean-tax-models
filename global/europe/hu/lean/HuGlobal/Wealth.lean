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
Ordinary domestic cash: 2025 single transfers; 2025 and 2026 unrelated gifts. The no-instrument gift exclusion applies through150000HUF;
inheritance has300000HUF per-heir movable exempt portion. -/
def cashAcquisitionScope (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? "facts").toOption.getD Lean.Json.null
  let one := g.transfers.length == 1 && boolField g.raw "singleOrdinaryCashAcquisition" &&
    boolField f "singleFullOwnershipDomesticOrdinaryCashAcquisition" &&
    boolField f "noEarlierGiftsDebtsOtherInheritanceOrForeignTaxClaimed"
  -- Itv. 11. § (2): "a 150 000 forintot meghaladja"; 12. § (1): each recipient's gift net value.
  let many := g.transfers.length > 1 && boolField g.raw "allOrdinaryCashAcquisitions" &&
    boolField f "allFullOwnershipDomesticOrdinaryCashAcquisitions" &&
    boolField f "noUnlistedGiftsDebtsOtherInheritanceOrForeignTaxClaimed" &&
    (transfersX g).all (fun tx => tx.1.kind == .gift && tx.1.relation == .unrelated &&
      tx.1.statutoryValue > 150000)
  (g.year == 2025 || (g.year == 2026 &&
    (transfersX g).all (fun tx => tx.1.kind == .gift && tx.1.relation == .unrelated))) &&
  boolField g.raw "resident" &&
  (one || many) &&
  boolField f "residentNaturalPerson" &&
  boolField f "cashIsPaymentInstrumentUnderItv102NotSavingsContractOrSecurity" &&
  boolField f "marketAndNetValueEqualDeclaredValue" &&
  boolField f "documentFactsExplicitlyKnown" &&
  boolField g.raw "giftInstrumentIssued" == boolField f "giftInstrumentIssued" &&
  boolField f "noOtherMovablesOrVehiclesOrPersonalEffects" &&
  boolField f "noEmploymentIncomeOrPITOrSocialContributionLiabilityForAcquisition" &&
  boolField f "noCharitablePublicEntityAgriculturalDebtReleaseOrConditionalRelief" &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty && tx.2.assetKind == some .other &&
    (tx.1.relation == .unrelated ||
     (tx.1.relation == .sibling && boolField f "siblingRelationshipDocumented")))

/-- Itv. 11. § (2): "a 150 000 forintot meghaladja"; NAV 38 (2025-09-01;
2026-10-01): "Ingó: a fizetőeszköz". A stated single domestic cash gift to an
unrelated recipient needs no separate cash-election flags. -/
private def ordinaryCashGiftScope (g : CanonGlobal) : Bool :=
  let rawTransfer := ((arrField g.raw "transfers").toList).getD 0 Lean.Json.null
  let statedType : String :=
    match rawTransfer.getObjVal? "assetType" with
    | .ok (.str s) => s
    | _ => ""
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    boolField g.raw "resident" && g.transfers.length == 1 &&
    (transfersX g).all (fun tx =>
      tx.1.kind == .gift && tx.1.relation == .unrelated && tx.1.prior.isEmpty &&
      ((tx.2.assetKind == some .other && (statedType == "" || statedType == "cash")) ||
       (tx.2.assetKind == none && statedType == "cash")))

def cashAcquisition (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.map fun (tx, i) =>
    let t := tx.1
    let value := pos t.statutoryValue
    let base := if t.relation == .sibling then 0 else
      if t.kind == .inheritance then pos (value - 300000) else
      if boolField g.raw "giftInstrumentIssued" || value > 150000 then value else 0
    charge .estate (if t.kind == .gift then "Ajándékozási illeték" else "Öröklési illeték") value (fun _ => base)
      (fun b => divR .down (1800 * b) BP)
      (event := if t.kind == .gift then s!"gift {i + 1}" else s!"inheritance {i + 1}")
      (statute := "Itv11(2),12(1),16(1)d,j,17(1)w,102(1)c; NAV2025/2026 ordinarycash:150000giftinstrumentthreshold,300000inheritanceexemptportion,18%")

def acquisitionCharges (g : CanonGlobal) : List Charge :=
  if cashAcquisitionScope g || ordinaryCashGiftScope g then cashAcquisition g else
  (transfersX g).flatMap fun (t, x) =>
    if x.assetKind == some .home then
      homeAcquisition.charges [t] "Itv. 12(2), 16(1)i-j, 17(1)p,w; residential ownership9%; NAV2025 booklets20/38; https://njt.jog.gov.hu/jogszabaly/1990-93-00-00"
    -- Itv. 11. § (2): "a 150 000 forintot meghaladja"; 12. § (1): "18 százalék".
    -- NAV 38 (2025-09-01; 2026-10-01): securities are movables; close-family exemptions do not include nieces or unrelated recipients.
    else if t.kind == .gift && x.assetKind == some .bonds &&
        (t.relation == .nieceNephew || t.relation == .unrelated) &&
        (boolField g.raw "giftInstrumentIssued" || t.statutoryValue > 150000) then
      [charge .estate "Ajándékozási illeték" (pos t.statutoryValue) id
        (fun b => divR .down (1800 * b) BP)
        (event := "bond gift")
        (statute := "Itv. 11. § (1)-(2), 12. § (1), 17. § (1) p); NAV 38 (2025/2026) ordinary movable gift")]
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
  (if !(cashAcquisitionScope g || ordinaryCashGiftScope g) && (transfersX g).any (fun tx => tx.2.assetKind != some .home) then ["4300 the 300 000 Ft movables exemption (16(1)d) and step-relatives 20 000 000 Ft (16(1)c) remain incomplete"] else [])
  ++ (if !(cashAcquisitionScope g || ordinaryCashGiftScope g) && (transfersX g).any (fun tx => tx.1.kind == .gift && tx.2.assetKind != some .home) then ["4300 non-residential gift duty and instrument facts (Itv11,17) remain incomplete"] else [])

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
