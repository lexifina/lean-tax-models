import R4Common

/-! # BF 2025: Transfers (P3-P7; generated from specs/pkgs/bf.json)

Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree) (CGI 2023 art. 478 (edition2023; LF2024/LFR2024/LF2025 checked for June2025 ordinary acquisitions)): art. 478: on each heir's or donee's net share, by fraction: up to 2 M / 2-5 M / 5-10 M / 10-50 M / above 50 M — direct line and spouses 0/0/1/2/5 %; siblings and third degree (uncles, aunts, nephews, nieces) 0/7/10/15/20 %; fourth degree and beyond and non-relatives 10/15/20/30/40 %. -/

namespace BfGlobal
open TaxKernel TaxKernel.Global

def gratuitBase : Family :=
  R4.estateBandFamily "Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)" [([.child, .spouse, .parent, .grandchild], [(2000000, 0), (5000000, 0), (10000000, 100), (50000000, 200)], 500), ([.sibling, .nieceNephew], [(2000000, 0), (5000000, 700), (10000000, 1000), (50000000, 1500)], 2000)] ([(2000000, 1000), (5000000, 1500), (10000000, 2000), (50000000, 3000)], 4000) [] 0 false "CGI 2023 art. 478 (edition2023; LF2024/LFR2024/LF2025 checked for June2025 ordinary acquisitions)"

/-- CGI2023 Art479, unchanged for the verified June2025 scope by LF2024/LFR2024/LF2025.
https://dgi.bf/wp-content/uploads/2023/10/CODE-GENERAL-DES-IMPOTS-2023-A-JOUR-AVEC-LA-LOI-DE-FINANCE-2023.pdf
Certified Burkinabe beneficiary: 100000XOF per living/represented child from the third,
capped at the principal due. Gift life certificates must be no older than one month. -/
def certifiedChildrenCreditScope25 (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? "facts").toOption.getD Lean.Json.null
  g.year == 2025 && g.transfers.length == 1 && boolField g.raw "resident" &&
  boolField f "residentNaturalPerson" &&
  boolField f "singleFullOwnershipDomesticCashDepositAcquisition" &&
  boolField f "documentedNetShareEqualsDeclaredCashValue" &&
  boolField f "noOtherDonationsWithUnpaidDuties" &&
  boolField f "noInheritedDebtLastIllnessFuneralCostOrSpecialServiceDeathReliefClaimed" &&
  boolField f "noFurnitureOrOtherAssetsInDocumentedInventory" &&
  boolField f "noSeparateFixedTestamentInventoryAcceptanceFeeInRequestedPrincipal" &&
  boolField f "noGovernmentCharitableOrOtherEntityRecipient" &&
  boolField g.raw "recipientBurkinabeNationality" && boolField f "beneficiaryBurkinabeNationality" &&
  boolField g.raw "childLifeOrDeathCertificatesProvided" && boolField f "allRequiredLifeOrDeathCertificatesProvided" &&
  intField g.raw "beneficiaryLivingOrRepresentedChildren" == intField f "certifiedLivingOrRepresentedBeneficiaryChildren" &&
  g.transfers.all (fun t => t.prior.isEmpty && (t.kind != .gift ||
    (boolField g.raw "childCertificatesWithinOneMonthOfGiftDeed" && boolField f "giftLifeCertificatesNoOlderThanOneMonth"))) &&
  (arrField g.raw "transfers").toList.all (fun t => strField t "assetKind" == "deposits" && strField t "assetCountry" == "BF")

def applyCertifiedChildrenCredit25 (g : CanonGlobal) (c : Charge) : Charge :=
  let ceiling := pos (intField g.raw "beneficiaryLivingOrRepresentedChildren" - 2) * 100000
  let reduction := if certifiedChildrenCreditScope25 g then appliedCredit false ceiling c.due else 0
  if reduction == 0 then c else
    { c with
      credit := c.credit + reduction
      due := c.due - reduction
      statute := "CGI478-479; LF2024/LFR2024/LF2025 June2025 verified: certified Burkinabe beneficiary childcredit100000XOF from third, nonrefundable" }

def gratuit : Family :=
  { gratuitBase with run := fun args g prev =>
      (gratuitBase.run args g prev).map (applyCertifiedChildrenCredit25 g) }

def gratuitT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 60000000, relation := .child }, { kind := .inheritance, value := 60000000, relation := .sibling }, { kind := .inheritance, value := 60000000, relation := .unrelated }] }
#guard ((gratuit.run [] gratuitT []).map (·.due)) == [1350000, 8710000, 17650000]

def transfersNotes (g : CanonGlobal) : List String :=
  []

end BfGlobal
