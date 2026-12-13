import VnGlobal.Pit
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Viet Nam 2025: PIT on investment income, transfers of capital, securities and real estate, inheritances and gifts (1100)
Source: Luật Thuế TNCN 04/2007/QH12, văn bản hợp nhất 103/VBHN-VPQH (2025) (`world/B03-asia-east-se/vn/law/van-ban-
hop-nhat-so-103-…txt`), art. 23 (2) "Biểu thuế toàn phần": investment income 5 %; capital transfers (art. 13 (1)) 20 %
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
        charge .pit "Thuế TNCN chuyển nhượng vốn (20 %)" d.gain pos (fun b => divR .down (2000 * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "art. 23 (2) đ")) }

def secF : Family :=
  { name := "1100 Thuế TNCN chuyển nhượng chứng khoán (0.1 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => [.listedShares].contains d.kind).map fun (d, i) =>
        charge .pit "Thuế TNCN chuyển nhượng chứng khoán (0.1 %)" d.proceeds pos (fun b => divR .down (10 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := if g.year == 2026 then
          "PIT Law103/VBHN-VPQH arts13(1),23(2) through 30 June 2026; Law109/2025/QH15 art13(2) from 1 July 2026: giá chuyển nhượng nhân (x) với thuế suất 0,1% theo từng lần chuyển nhượng"
        else "PIT Law103/VBHN-VPQH (27 August 2025) arts13(1),23(2): securities price for each transfer, 0.1%") }
def reF : Family :=
  { name := "1100 Thuế TNCN chuyển nhượng bất động sản (2 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => [.home, .realEstate, .land].contains d.kind).map fun (d, i) =>
        charge .pit "Thuế TNCN chuyển nhượng bất động sản (2 %)" d.proceeds pos (fun b => divR .down (200 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "art. 23 (2) e") }
/-- Official Gazette 103/VBHN-VPQH (11 September 2025), Arts3(9)-(10),4(4),18,23(2)d.
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/8/46034/58648-1-20251283-1284103-vbhn-vpqh.pdf
2025 and 2026 through June: "vượt trên 10 triệu đồng" per receipt; "Thu nhập từ thừa kế, quà tặng 10" percent.
Only enumerated registered assets are in scope; qualifying family real estate is exempt. -/
def acquisitionFacts25 (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjVal? TaxKernel.K.«facts».name).toOption.getD Lean.Json.null

/-- Family real estate, national Vietnam PIT: 28/VBHN-VPQH and
103/VBHN-VPQH Art.4(4): "ông nội, bà nội với cháu nội; ông ngoại, bà ngoại với cháu ngoại".
Law109/2025/QH15 Art.4(1) repeats the relationship from 1 July 2026 (Art.29(1)).
Arts3(9)-(10) of the old law and Art.3(9) of Law109 include "bất động sản",
not only homes. Existing category, residence, statutory-value and event facts remain required.
Official records, versions, original words and hashes:
Y26D/sources/vn_family_realestate_2025_2026_read.json.
https://congbao.chinhphu.vn/van-ban/van-ban-hop-nhat-so-103-vbhn-vpqh-46034.htm
https://congbaocdn.chinhphu.vn/180507251028987904/2026/1/24/109signed-17692403594311667615452.pdf -/
def acquisitionRealEstate25 (x : TransferX) : Bool :=
  match x.assetKind with
  | some k => k.isRealEstate
  | none => false

def acquisitionScope25 (g : CanonGlobal) : Bool :=
  let f := acquisitionFacts25 g
  (g.year == 2025 || g.year == 2026) && g.entity != .company && g.transfers.length == 1 && TaxKernel.K.«resident».bool g.raw &&
  TaxKernel.K.«singleAcquisitionOnDeclaredDate».bool g.raw &&
  TaxKernel.K.«residentNaturalPerson».bool f &&
  TaxKernel.K.«singleFullOwnershipDomesticAcquisitionOnDeclaredDate».bool f &&
  TaxKernel.K.«declaredValueEqualsStatutoryTaxValue».bool f &&
  TaxKernel.K.«noEstateDebtOtherAcquisitionEmploymentOrForeignTaxCreditClaimed».bool f &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty &&
    ((tx.2.assetKind == some .deposits &&
      TaxKernel.K.«cashDepositIsOrdinaryUnregisteredCashNotRegisteredOwnershipAsset».bool f) ||
     ((tx.2.assetKind == some .listedShares || tx.2.assetKind == some .unlistedShares) &&
      TaxKernel.K.«sharesAreTaxableSecuritiesOrCapitalInEconomicOrganization».bool f) ||
     acquisitionRealEstate25 tx.2) &&
    (!acquisitionRealEstate25 tx.2 ||
      !TaxKernel.K.«realEstateQualifyingFamilialRelationshipDocumented».bool f ||
      [Relation.spouse, .child, .parent, .grandchild, .sibling].contains tx.1.relation))

/-- Ordinary unregistered cash is outside PIT Law103/VBHN-VPQH (27 August 2025)
art.3(10) and Law109/2025/QH15 art.3(9), effective for gifts from 1 July 2026:
"chứng khoán, phần vốn ... bất động sản và ... tài sản ... đăng ký".
The cash fact and every transfer asset class must be declared; the statutes do
not limit this exclusion to a single cash gift. Registered and mixed assets keep
their existing assessment requirements. -/
def giftCashKnown (g : CanonGlobal) : Bool :=
  !g.transfers.isEmpty &&
  (transfersX g).all (fun tx => tx.2.assetKind == some .deposits &&
    TaxKernel.K.«cashDepositIsOrdinaryUnregisteredCashNotRegisteredOwnershipAsset».bool (acquisitionFacts25 g))

def acquisitionExempt25 (g : CanonGlobal) (t : Transfer) (x : TransferX) : Bool :=
  let f := acquisitionFacts25 g
  x.assetKind == some .deposits ||
  (acquisitionRealEstate25 x && TaxKernel.K.«realEstateQualifyingFamilialRelationshipDocumented».bool f &&
    (((t.relation == .child || t.relation == .parent) &&
      TaxKernel.K.«childAndParentAreBiologicalOrLegallyAdopted».bool f) ||
     (t.relation == .spouse && TaxKernel.K.«spouseLegalMarriageDocumented».bool f) ||
     (t.relation == .sibling && TaxKernel.K.«siblingMeansFullSibling».bool f) ||
     t.relation == .grandchild))

def giftF : Family :=
  { name := "1100 PIT on inheritances and gifts", covers := [.pit],
    run := fun _ g _ =>
      if acquisitionScope25 g then
        (transfersX g).zipIdx.map fun ((t, x), i) =>
          charge .pit "Thuế TNCN thừa kế, quà tặng (10 %)" t.statutoryValue
            (fun v => if acquisitionExempt25 g t x then 0 else pos (v - 10000000))
            (fun b => divR .down (1000 * b) BP)
            (event := s!"transfer {i + 1}")
            (statute := "28/VBHN-VPQH2025 and 103/VBHN-VPQH2025 Arts3(9)-(10),4(4),18,23(2)d; specified domestic cash, securities, companycapital or real estate")
      else [] }

def families : List Family := [fam0, fam1, secF, reF, giftF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [5000]
#guard (secF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 1000000, cost := 1 }] } []).map (·.due) == [1000]
#guard (giftF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 110000000, relation := .unrelated }] } []).map (·.due) == []

end VnGlobal.Capital
