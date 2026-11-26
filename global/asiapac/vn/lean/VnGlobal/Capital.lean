import VnGlobal.Pit
import TaxKernel.Global2.TransferX

/-!
# Viet Nam 2025: PIT on investment income, transfers of capital, securities and real estate, inheritances and gifts (1100)
Source: Luật Thuế TNCN 04/2007/QH12, văn bản hợp nhất 103/VBHN-VPQH (2025), art. 23 (2) "Biểu thuế toàn phần": investment income 5 %; capital transfers (art. 13 (1)) 20 %
(of the gain); securities transfers 0.1 % (of the price); real estate transfers 2 % (of the price); inheritances and gifts
10 % (above VND 10 m, art. 18). Deposit interest is exempt (art. 4).
-/

namespace VnGlobal.Capital
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        charge .pit "Thuế TNCN thu nhập từ đầu tư vốn (5 %)" i.amount pos (fun b => divR .down (500 * b) BP) (event := s!"income {k + 1}") (level := .central) (statute := "Luật 04/2007 (hợp nhất 103/VBHN) art. 23 (2) a")) }

def fam1 : Family :=
  { name := "1100 capital gains", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.disposals.zipIdx.filter fun (d, _) => [.unlistedShares].contains d.kind).map fun (d, k) =>
        charge .pit "Thuế TNCN chuyển nhượng vốn (20 %)" d.gain pos (fun b => divR .down (2000 * b) BP) (event := s!"disposal {k + 1}") (level := .central) (statute := "art. 23 (2) đ")) }

def secF : Family :=
  { name := "1100 Thuế TNCN chuyển nhượng chứng khoán (0.1 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => [.listedShares].contains d.kind).map fun (d, i) =>
        charge .pit "Thuế TNCN chuyển nhượng chứng khoán (0.1 %)" d.proceeds pos (fun b => divR .down (10 * b) BP) (event := s!"disposal {i + 1}") (statute := "art. 23 (2) đ") }
def reF : Family :=
  { name := "1100 Thuế TNCN chuyển nhượng bất động sản (2 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => [.home, .realEstate, .land].contains d.kind).map fun (d, i) =>
        charge .pit "Thuế TNCN chuyển nhượng bất động sản (2 %)" d.proceeds pos (fun b => divR .down (200 * b) BP) (event := s!"disposal {i + 1}") (statute := "art. 23 (2) e") }
/-- Official Government Gazette 28/VBHN-VPQH (26 February 2025), Arts3(9)-(10),4(4),18,23(2)d.
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/2/44467/55485-1-2025541-54228-vbhn-vpqh.pdf
Single domestic resident acquisition with declared statutory valuation and explicit asset facts.
Cash is outside the enumerated income scope; qualifying family real estate is exempt. -/
def acquisitionFacts25 (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjVal? "facts").toOption.getD Lean.Json.null

def acquisitionScope25 (g : CanonGlobal) : Bool :=
  let f := acquisitionFacts25 g
  g.year == 2025 && g.transfers.length == 1 && boolField g.raw "resident" &&
  boolField g.raw "singleAcquisitionOnDeclaredDate" &&
  boolField f "residentNaturalPerson" &&
  boolField f "singleFullOwnershipDomesticAcquisitionOnDeclaredDate" &&
  boolField f "declaredValueEqualsStatutoryTaxValue" &&
  boolField f "noEstateDebtOtherAcquisitionEmploymentOrForeignTaxCreditClaimed" &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty &&
    ((tx.2.assetKind == some .deposits &&
      boolField f "cashDepositIsOrdinaryUnregisteredCashNotRegisteredOwnershipAsset") ||
     ((tx.2.assetKind == some .listedShares || tx.2.assetKind == some .unlistedShares) &&
      boolField f "sharesAreTaxableSecuritiesOrCapitalInEconomicOrganization") ||
     tx.2.assetKind == some .home))

def acquisitionExempt25 (g : CanonGlobal) (t : Transfer) (x : TransferX) : Bool :=
  let f := acquisitionFacts25 g
  x.assetKind == some .deposits ||
  (x.assetKind == some .home && boolField f "realEstateQualifyingFamilialRelationshipDocumented" &&
    (((t.relation == .child || t.relation == .parent) &&
      boolField f "childAndParentAreBiologicalOrLegallyAdopted") ||
     (t.relation == .spouse && boolField f "spouseLegalMarriageDocumented") ||
     (t.relation == .sibling && boolField f "siblingMeansFullSibling")))

def giftF : Family :=
  { name := "1100 PIT on inheritances and gifts", covers := [.pit],
    run := fun _ g _ =>
      if acquisitionScope25 g then
        (transfersX g).zipIdx.map fun ((t, x), i) =>
          charge .pit "Thuế TNCN thừa kế, quà tặng (10 %)" t.statutoryValue
            (fun v => if acquisitionExempt25 g t x then 0 else pos (v - 10000000))
            (fun b => divR .down (1000 * b) BP)
            (event := s!"transfer {i + 1}")
            (statute := "28/VBHN-VPQH2025 Arts3(9)-(10),4(4),18,23(2)d; specified domestic cash, securities, companycapital or home")
      else
        g.transfers.zipIdx.map fun (t, i) =>
          charge .pit "Thuế TNCN thừa kế, quà tặng (10 %)" t.statutoryValue (fun v => pos (v - 10000000)) (fun b => divR .down (1000 * b) BP) (event := s!"transfer {i + 1}") (statute := "art. 18, art. 23 (2) d; asset classification and exemption facts may be incomplete") }

def families : List Family := [fam0, fam1, secF, reF, giftF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !acquisitionScope25 g && g.transfers.any (fun t => t.relation == .spouse || t.relation == .child || t.relation == .parent) then ["exemption of transfers between spouses, parents and children of real estate (art. 4 (1), (4)) not modelled"] else [])

#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [5000]
#guard (secF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 1000000, cost := 1 }] } []).map (·.due) == [1000]
#guard (giftF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 110000000, relation := .unrelated }] } []).map (·.due) == [10000000]

end VnGlobal.Capital
