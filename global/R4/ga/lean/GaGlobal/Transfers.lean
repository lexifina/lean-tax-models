import R4Common

/-! # GA 2025: Transfers (P3-P7; generated from specs/pkgs/ga.json)

Droits de mutation par décès (CGI art. 611 (tariff by share and relationship), art. 615 (20 000 000 F abatement, direct line and spouses), art. 618 1° (children and spouses exempt)): art. 611: "Les droits de mutation par décès sont fixés au taux ci-après pour la part nette recueillie par chaque ayant droit": fractions 1-200 000, 200 001-1 000 000, 1 000 001-2 000 000, over 2 000 000 F: first-degree descendants and spouses exempt; descendants beyond the first degree (deceased leaving 1 child) exempt/5/9/14 %; ascendants (no child) 8/14/16/20 %; brothers and sisters 10/18/22/25 %; uncles/aunts, nephews/nieces 13/22/25/27 %; great-uncles, cousins 15/24/26/30 %; beyond the 4th degree and non-relatives 18/26/28/35 % (read on the pdftotext -layout page). art. 615: "il est effectué sur l'ensemble des parts recueillies par les ayants droits en ligne directe et par le ou les conjoints un abattement de 20.000.000 FCFA", plus 10 000 000 per child or dependent ascendant.

Droits de mutation entre vifs (donations) (CGI art. 605 (tariff by share, relationship and the donor's children), art. 615 (20 000 000 F abatement, also for gifts)): art. 605: "Les droits d'enregistrement des mutations entre vifs sont perçus selon les quotités ... pour la part nette recueillie par chaque ayant droit": fractions 1-200 000, 200 001-1 000 000, 1 000 001-2 000 000, over 2 000 000 F; first-degree descendants (donor with 1 child) exempt/4/8/12 %; beyond the first degree (1 child) exempt/5/9/14 %; spouses (1 child) 3/6/10/14 %; ascendants (no child) 8/14/16/20 %; brothers and sisters 10/18/22/25 %; uncles, nephews 13/22/25/27 %; great-uncles, cousins 15/24/26/30 %; beyond the 4th degree and non-relatives 18/28/28/35 % (pdftotext -layout). Reduced by 25 % for gifts by marriage contract and donations-partages. art. 615 applies the abatement 'aussi bien en cas de donation que de succession'. -/

namespace GaGlobal
open TaxKernel TaxKernel.Global

def successionLegacy : Family :=
  R4.estateBandFamily "Droits de mutation par décès" [([.child, .spouse], [(200000, 0), (1000000, 0), (2000000, 0)], 0), ([.grandchild], [(200000, 0), (1000000, 500), (2000000, 900)], 1400), ([.parent], [(200000, 800), (1000000, 1400), (2000000, 1600)], 2000), ([.sibling], [(200000, 1000), (1000000, 1800), (2000000, 2200)], 2500), ([.nieceNephew], [(200000, 1300), (1000000, 2200), (2000000, 2500)], 2700), ([.otherRelative], [(200000, 1500), (1000000, 2400), (2000000, 2600)], 3000)] ([(200000, 1800), (1000000, 2600), (2000000, 2800)], 3500) [.grandchild, .parent] 20000000 false "CGI art. 611 (tariff by share and relationship), art. 615 (20 000 000 F abatement, direct line and spouses), art. 618 1° (children and spouses exempt)" (onlyKind := some .inheritance)

/-- CGI2025 Arts611,612,613: the ordinary net-share tariff is subject to
the10percent levy on gross liquid estate assets when the ordinary charge is lower.
Official DGI2025 consolidation, SHA25669fdb3d87ede508e412fed7561a256ced70401778ca25489ec90454b1fefdca9:
https://dgi.ga/wp-content/uploads/dgi-content/d1dde772234076c5d2bc0a8d8d3db573ed3d8fdd6c3e869c8c57cd181a81bb70/assets/dgi/2d50ab6c2e-Gabon-CGI-2025.pdf
One complete estate and collateral/unrelated heir; qualified debt and all gross,
liquid and net values supplied. Arts615/617/618 and special claims are excluded. -/
def completeCashMinimumEstate25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (strField g.raw "eventDate").startsWith "2025" &&
  (strField g.raw "deathDate").startsWith "2025" &&
  g.transfers.length == 1 && g.assets.isEmpty && g.purchases.isEmpty &&
  boolField g.raw "gaEstateCompleteFacts" &&
  boolField g.raw "gaOneDecedentOneHeirWholeEstateConfirmed" &&
  boolField g.raw "gaNetAndGrossLiquidValuesConfirmed" &&
  boolField g.raw "gaDebtsDeductibleUnder456And460Confirmed" &&
  boolField g.raw "gaNoOtherDeductionsAbatementsOrCreditsConfirmed" &&
  boolField g.raw "gaHeirHasFewerThanThreeChildrenConfirmed" &&
  boolField g.raw "gaNoPriorGiftsOrOtherTransfersConfirmed" &&
  boolField g.raw "gaNoDirectLineSpouseWarOrSpecialExemptionConfirmed" &&
  boolField g.raw "gaNoFarmBusinessForeignOrOtherSpecialAssetsConfirmed" &&
  intField g.raw "gaGrossEstateValue" > 0 &&
  intField g.raw "gaGrossLiquidEstateValue" >= 0 &&
  intField g.raw "gaGrossLiquidEstateValue" <= intField g.raw "gaGrossEstateValue" &&
  intField g.raw "gaQualifiedEstateDebts" >= 0 &&
  g.transfers.all (fun t => t.kind == .inheritance && t.prior.isEmpty &&
    t.businessValue == 0 && t.homeValue == 0 && t.statutoryValue >= 0 &&
    [Relation.sibling, .nieceNephew, .unrelated].contains t.relation &&
    t.statutoryValue + intField g.raw "gaQualifiedEstateDebts" == intField g.raw "gaGrossEstateValue")

def cashMinimumCharge25 (cash : Int) (ch : Charge) : Charge :=
  { ch with due := max ch.due (divR .down (1000 * cash) BP), statute := "CGI2025Arts611/612/613: ordinarynetsharechargeor10percentgrossliquidestatelevy, whicheverhigher; onecompletecollateral/unrelatedheir; qualifieddebt/net/grosscash given; otherreliefs excluded" }

/-- Scoped overlay generated from cover/Y26D/generator_inputs/ga_ordinary_rounding.json
after the base package generator.
CGI421: "fractions de sommes et valeurs inférieures à 20.000 FCFA".
Zero liquidity/debt and ordinary duty at least20000FCFA keep the unresolved
Article426 declaration minimum and Article612 base interaction outside this scope. -/
def succession : Family :=
  { successionLegacy with run := fun args g prev =>
      if completeCashMinimumEstate25 g then
        let ordinary := successionLegacy.run args g prev
        let roundedG : CanonGlobal := { g with transfers := g.transfers.map fun t =>
          { t with assessed := (t.statutoryValue / 20000) * 20000 } }
        let rounded := successionLegacy.run args roundedG prev
        if (intField g.raw "gaGrossLiquidEstateValue" == 0 &&
            intField g.raw "gaQualifiedEstateDebts" == 0 &&
            rounded.length == 1 && rounded.all (fun ch => ch.due >= 20000)) then
          (rounded.map (fun ch => { ch with statute := "CGI arts. 421, 611: net-share fractions below 20000 FCFA disregarded; one confirmed complete collateral or unrelated estate, zero liquidity and debts; rounded ordinary duty at least 20000 FCFA. CGI 2025 and held 2026 LFI/LFR reviewed; lower-duty and separate liquidity-levy scope not determined." }))
        else (ordinary.map (cashMinimumCharge25 (intField g.raw "gaGrossLiquidEstateValue")))
      else successionLegacy.run args g prev }

def successionT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 100000000, relation := .child }, { kind := .inheritance, value := 100000000, relation := .grandchild }, { kind := .inheritance, value := 100000000, relation := .parent }, { kind := .inheritance, value := 100000000, relation := .sibling }, { kind := .inheritance, value := 100000000, relation := .nieceNephew }, { kind := .inheritance, value := 100000000, relation := .otherRelative }, { kind := .inheritance, value := 100000000, relation := .unrelated }] }
#guard ((succession.run [] successionT []).map (·.due)) == [0, 11050000, 15888000, 24884000, 26912000, 29882000, 34824000]

def donationBase : Family :=
  R4.estateBandFamily "Droits de mutation entre vifs (donations)" [([.child], [(200000, 0), (1000000, 400), (2000000, 800)], 1200), ([.grandchild], [(200000, 0), (1000000, 500), (2000000, 900)], 1400), ([.spouse], [(200000, 300), (1000000, 600), (2000000, 1000)], 1400), ([.parent], [(200000, 800), (1000000, 1400), (2000000, 1600)], 2000), ([.sibling], [(200000, 1000), (1000000, 1800), (2000000, 2200)], 2500), ([.nieceNephew], [(200000, 1300), (1000000, 2200), (2000000, 2500)], 2700), ([.otherRelative], [(200000, 1500), (1000000, 2400), (2000000, 2600)], 3000)] ([(200000, 1800), (1000000, 2800), (2000000, 2800)], 3500) [.child, .grandchild, .parent, .spouse] 20000000 true "CGI art. 605 (tariff by share, relationship and the donor's children), art. 615 (20 000 000 F abatement, also for gifts)" (onlyKind := some .gift)

/-- CGI art. 606, last paragraph: « La perception est effectuée en ajoutant à la valeur des biens compris dans la
donation, celle des biens qui ont fait l'objet de donations antérieures et en considérant ceux de ces biens dont la
transmission n'aura pas été assujettie au droit ... comme inclus dans les tranches plus élevées »: a gift with `prior`
gifts from the same donor bears the duty on the total less the duty on the earlier gifts. -/
def donation : Family :=
  { donationBase with run := fun args g prev =>
      let dueOf (t : Transfer) (v : Int) : Int :=
        sumInts ((donationBase.run args { g with transfers := [{ t with value := v, assessed := -1, prior := [] }] } prev).map (·.due))
      (donationBase.run args g prev).map fun c =>
        match g.transfers.zipIdx.find? (fun (t, i) => t.kind == .gift && !t.prior.isEmpty && c.event == s!"transfer {i + 1} (gift)") with
        | some (t, _) =>
          let p := sumInts (t.prior.map (·.1))
          let d := dueOf t (t.statutoryValue + p) - dueOf t p
          { c with gross := d, due := d, credit := 0, statute := c.statute ++ "; art. 606 dernier alinéa: donations antérieures ajoutées (droit sur le cumul moins droit sur les donations antérieures)" }
        | none => c }

def donationT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 100000000, relation := .child }, { kind := .gift, value := 100000000, relation := .grandchild }, { kind := .gift, value := 100000000, relation := .spouse }, { kind := .gift, value := 100000000, relation := .parent }, { kind := .gift, value := 100000000, relation := .sibling }, { kind := .gift, value := 100000000, relation := .nieceNephew }, { kind := .gift, value := 100000000, relation := .otherRelative }, { kind := .gift, value := 100000000, relation := .unrelated }] }
#guard ((donation.run [] donationT []).map (·.due)) == [9472000, 11050000, 11074000, 15888000, 24884000, 26912000, 29882000, 34840000]

def transfersNotes (g : CanonGlobal) : List String :=
  (if !completeCashMinimumEstate25 g && !(g.transfers.isEmpty && g.assets.isEmpty) then ["CGI art. 611: rates for grandchildren use the 'one child' row and for ascendants the 'no child' row; the art. 615 abatement (20 000 000 F + 10 000 000 per child) is applied as 20 000 000 F per transfer to a grandchild or parent; art. 612 10 % levy on liquid estate assets and art. 617 large-family reduction not applied"] else []) ++ (if !(g.transfers.isEmpty && g.assets.isEmpty) then ["CGI art. 605: rows for a donor with one child (ascendants: no child); the art. 615 abatement applied as 20 000 000 F per gift in the direct line or to a spouse; prior gifts and the 25 % reduction not applied"] else [])

end GaGlobal
